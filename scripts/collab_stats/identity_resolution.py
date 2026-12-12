#!/usr/bin/env python3
"""Step 3: link people across Zulip, git and GitHub; build one event table and weekly/window counts.

Inputs:
  --zulip      Zulip JSONL dump (fetch_zulip.py)
  --github     directory of GitHub JSONL files (fetch_github.py)
  --repo/--ref git checkout of teorth/equational_theories and the ref to read (pin it; see README)
  --overrides  hand-reviewed identity links (private/identity_overrides.csv)

Outputs (in --outdir):
  combined_weekly{tag}.csv     weekly people counts by channel (aggregate; publishable)
  combined_summary{tag}.json   window totals by channel (aggregate; publishable)
  private/gh_users.json        cache of GitHub profiles (one API call per login; reused if present)
  private/identity_map.csv     person <-> Zulip ids, logins, emails, names, how linked      (PRIVATE)
  private/identity_candidates.csv  weak evidence, recorded but NOT merged                (PRIVATE)
  private/events.csv           every event: utc, person_id, source, kind, ref              (PRIVATE)

Linking rules. Only strong evidence merges identities automatically:
  zulip_visible_email  a Zulip account's visible email (connects it to git emails)
  gh_noreply           git email <id>+<login>@users.noreply.github.com -> that login
  squash_pr            single-parent commit == a merged PR's merge_commit_sha -> commit email <-> PR author
                       (only if every such PR for that email has the same author)
  name_exact           identical normalized full name (>= 2 words) across Zulip / GitHub profile / git
  git_name             git emails sharing one normalized author name (>= 2 words)
  manual_<confidence>  a row of --overrides with confidence >= --min-confidence
Weak evidence goes to identity_candidates.csv only: similar names, Zulip posts announcing someone's PRs.

"Active" = a direct action (common.DIRECT_KINDS). Commits are dated by author date;
the commit date (when merged) is kept in the event's ref.
"""
import argparse
import collections
import csv
import datetime as dt
import json
import re
import subprocess
import unicodedata
from pathlib import Path

from common import (
    DIRECT_KINDS,
    GIT_AI_AGENTS,
    GIT_BOTS,
    MAIN_END,
    MAIN_START,
    ZULIP_BOTS,
    iso_week_label,
    week_segments,
    week_start,
    window_part,
)

NOREPLY = re.compile(r"^(?:(\d+)\+)?([A-Za-z0-9-]+)@users\.noreply\.github\.com$", re.IGNORECASE)
COAUTHOR = re.compile(r"^\s*Co-authored-by:\s*(.*?)\s*<([^>]+)>\s*$", re.IGNORECASE | re.MULTILINE)
PR_REF = re.compile(r"(?:equational#|github\.com/teorth/equational_theories/(?:pull|issues)/)(\d+)")
GITHUB_FILES = ("issues_and_prs", "pulls", "issue_comments", "pr_review_comments", "issue_events")
RANK = {"certain": 2, "probable": 1, "uncertain": 0}


def norm(name):
    """Normalise a name for comparison.

    The result is insensitive to case, accents, punctuation and parenthesised text.

    Args:
        name: A display name, or ``None``.

    Returns:
        The normalised name, or an empty string if ``name`` is empty or ``None``.
    """
    if not name:
        return ""
    s = unicodedata.normalize("NFKD", name)
    s = "".join(c for c in s if not unicodedata.combining(c)).casefold()
    s = re.sub(r"\(.*?\)", " ", s)
    s = re.sub(r"[^a-z0-9 ]+", " ", s)
    return " ".join(s.split())


def is_gh_bot(user):
    """Decide whether a GitHub user object belongs to a bot.

    Args:
        user: A GitHub user object from the API, or ``None``.

    Returns:
        True if ``user`` is missing, has type ``"Bot"``, or has a login ending in ``[bot]``.
    """
    return (not user) or user.get("type") == "Bot" or user["login"].endswith("[bot]")


def ts(s):
    """Parse an ISO 8601 timestamp from the GitHub API into UTC.

    Args:
        s: A timestamp such as ``"2024-09-26T12:00:00Z"``.

    Returns:
        A timezone-aware ``datetime`` in UTC.
    """
    return dt.datetime.fromisoformat(s).astimezone(dt.UTC)


def load_jsonl(path):
    """Read a JSON Lines file.

    Args:
        path: Path to the file, with one JSON value per line.

    Returns:
        A list with one parsed value per line.
    """
    with Path(path).open() as f:
        return [json.loads(line) for line in f]


def write_csv(path, header, rows):
    """Write a header row and data rows to a CSV file.

    Args:
        path: Destination file. It is overwritten.
        header: Column names.
        rows: Iterable of row sequences, each matching ``header``.
    """
    with Path(path).open("w", newline="") as f:
        w = csv.writer(f)
        w.writerow(header)
        w.writerows(rows)


class UnionFind:
    """Disjoint-set structure that records why nodes were merged.

    Attributes:
        parent: Parent pointer for each node. A root points to itself.
        why: For each node, the set of linking rules that touched it.
    """
    def __init__(self):
        """Create an empty structure.
        """
        self.parent = {}
        self.why = collections.defaultdict(set)

    def add(self, x):
        """Register a node as its own set if it is not already known.

        Args:
            x: The node identifier.
        """
        self.parent.setdefault(x, x)

    def find(self, x):
        """Return the root of the set containing a node, compressing the path.

        Args:
            x: The node identifier. It is added if unknown.

        Returns:
            The root identifier of the set containing ``x``.
        """
        self.add(x)
        while self.parent[x] != x:
            self.parent[x] = self.parent[self.parent[x]]
            x = self.parent[x]
        return x

    def union(self, a, b, reason):
        """Merge the sets of two nodes and record the reason on both.

        Args:
            a: One node identifier.
            b: The other node identifier.
            reason: Name of the linking rule, for example ``"name_exact"``.
        """
        ra, rb = self.find(a), self.find(b)
        self.why[a].add(reason)
        self.why[b].add(reason)
        if ra != rb:
            self.parent[ra] = rb


def read_git(repo, ref):
    """Read the commit history of a git ref.

    Args:
        repo: Path to a git checkout.
        ref: Ref to read, such as a commit hash. All of its ancestors are included.

    Returns:
        A tuple ``(commits, first_parent)``. ``commits`` is a list of dicts with the
        keys ``sha``, ``name``, ``email`` (lower-cased), ``adate`` and ``cdate`` (ISO
        dates), ``nparents``, ``first_parent`` and ``coauthors`` (a list of
        ``(name, email)`` pairs taken from ``Co-authored-by`` trailers).
        ``first_parent`` is the set of commit hashes on the first-parent chain.

    Raises:
        subprocess.CalledProcessError: If a git command fails.
    """
    fmt = "%H%x1f%an%x1f%ae%x1f%aI%x1f%cI%x1f%P%x1f%B%x1e"
    out = subprocess.run(["git", "-C", str(repo), "log", ref, f"--format={fmt}"],
                         capture_output=True, text=True, check=True).stdout
    first_parent = set(subprocess.run(["git", "-C", str(repo), "rev-list", "--first-parent", ref],
                                      capture_output=True, text=True, check=True).stdout.split())
    commits = []
    for rec in out.split("\x1e"):
        rec = rec.strip("\n")
        if not rec:
            continue
        h, an, ae, ad, cd, parents, body = rec.split("\x1f")
        commits.append({"sha": h, "name": an, "email": ae.lower(), "adate": ad, "cdate": cd,
                        "nparents": len(parents.split()), "first_parent": h in first_parent,
                        "coauthors": [(n, e.lower()) for n, e in COAUTHOR.findall(body)]})
    return commits, first_parent


def github_profiles(logins, cache_path, fetch):
    """Return GitHub profiles for a set of logins, fetching missing ones on request.

    Profiles are cached in a JSON file, which is rewritten every ten fetches.

    Args:
        logins: Set of GitHub logins to look up.
        cache_path: JSON cache file. It is read if present and rewritten as profiles
            are fetched.
        fetch: If True, call ``gh api`` for logins missing from the cache. If False,
            fail instead.

    Returns:
        A dict from login to profile. A login whose fetch failed maps to a dict with
        an ``error`` key.

    Raises:
        SystemExit: If profiles are missing and ``fetch`` is False.
    """
    profiles = json.loads(cache_path.read_text()) if cache_path.exists() else {}
    todo = sorted(logins - profiles.keys())
    print(f"github human logins {len(logins)}; profiles cached {len(logins) - len(todo)}, missing {len(todo)}",
          flush=True)
    if todo and not fetch:
        raise SystemExit(f"{len(todo)} GitHub profiles missing from {cache_path}; rerun with --fetch-profiles")
    for i, login in enumerate(todo, 1):
        r = subprocess.run(["gh", "api", f"users/{login}"], check=False, capture_output=True, text=True)
        profiles[login] = json.loads(r.stdout) if r.returncode == 0 else {"login": login, "error": r.stderr.strip()}
        if i % 10 == 0 or i == len(todo):
            cache_path.write_text(json.dumps(profiles))
            print(f"  profiles fetched {i}/{len(todo)}", flush=True)
    return profiles


def main():
    """Link identities across Zulip, GitHub and git, and write the outputs.

    Writes weekly counts and window totals to ``--outdir`` (suffixed by ``--tag``)
    and per-person tables to ``<outdir>/private/``. Options: ``--zulip``,
    ``--github``, ``--repo``, ``--ref``, ``--overrides``,
    ``--min-confidence``, ``--tag`` and ``--fetch-profiles``. The module docstring
    gives the linking rules.
    """
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--zulip", required=True)
    ap.add_argument("--github", required=True)
    ap.add_argument("--repo", required=True)
    ap.add_argument("--ref", required=True, help="git ref to read; pin a commit for reproducibility")
    ap.add_argument("--overrides", required=True)
    ap.add_argument("--outdir", default="collab_stats")
    ap.add_argument("--min-confidence", default="certain", choices=list(RANK),
                    help="lowest override confidence that is merged (default: certain = strict)")
    ap.add_argument("--tag", default="", help="suffix for the aggregate output files, e.g. _probable")
    ap.add_argument("--fetch-profiles", action="store_true",
                    help="fetch GitHub profiles missing from the cache (needs gh auth); otherwise fail")
    args = ap.parse_args()
    outdir = Path(args.outdir)
    priv = outdir / "private"
    priv.mkdir(parents=True, exist_ok=True)

    # ---------- load ----------
    zmsgs = [m for m in load_jsonl(args.zulip) if m["sender_email"] not in ZULIP_BOTS]
    gh = {name: load_jsonl(Path(args.github) / f"{name}.jsonl") for name in GITHUB_FILES}
    print(f"zulip {len(zmsgs)} msgs; github " + ", ".join(f"{k} {len(v)}" for k, v in gh.items()), flush=True)
    commits, first_parent = read_git(args.repo, args.ref)
    print(f"git {len(commits)} commits on {args.ref} ({len(first_parent)} first-parent)", flush=True)

    logins = set()
    for user in ([it["user"] for it in gh["issues_and_prs"]] +
                 [c["user"] for c in gh["issue_comments"] + gh["pr_review_comments"]] +
                 [e.get(k) for e in gh["issue_events"] for k in ("actor", "assignee")] +
                 [pr.get("merged_by") for pr in gh["pulls"]]):
        if user and not is_gh_bot(user):
            logins.add(user["login"])
    profiles = github_profiles(logins, priv / "gh_users.json", args.fetch_profiles)

    # ---------- nodes and strong edges ----------
    uf = UnionFind()
    zname = {}
    for m in zmsgs:
        z = f"z:{m['sender_id']}"
        uf.add(z)
        zname[z] = m["sender_full_name"]
        email = m["sender_email"].lower()
        if not email.endswith("@leanprover.zulipchat.com"):   # Zulip hides most emails behind this domain
            uf.union(z, f"e:{email}", "zulip_visible_email")
    for login in logins:
        uf.add(f"gh:{login}")

    git_names = collections.defaultdict(set)              # normalized name -> emails
    email_display = collections.defaultdict(collections.Counter)  # email -> raw names used
    agents_seen = set()                                   # AI-agent emails met (and excluded) in git
    for c in commits:
        for name, email in [(c["name"], c["email"])] + c["coauthors"]:
            if email in GIT_AI_AGENTS:
                agents_seen.add(email)
            if "[bot]" in name or "[bot]" in email or email in GIT_BOTS:
                continue
            uf.add(f"e:{email}")
            email_display[email][name] += 1
            if len(norm(name).split()) >= 2:
                git_names[norm(name)].add(email)
            m = NOREPLY.match(email)
            if m:
                uf.union(f"e:{email}", f"gh:{m.group(2)}", "gh_noreply")
    for emails in git_names.values():
        emails = sorted(emails)
        for email in emails[1:]:
            uf.union(f"e:{emails[0]}", f"e:{email}", "git_name")

    by_sha = {c["sha"]: c for c in commits}
    votes = collections.defaultdict(collections.Counter)
    for pr in gh["pulls"]:
        c = by_sha.get(pr.get("merge_commit_sha") or "")
        if pr.get("merged_at") and c and c["nparents"] == 1 and not is_gh_bot(pr["user"]):
            votes[c["email"]][pr["user"]["login"]] += 1
    squash_conflicts = []
    for email, cnt in votes.items():
        if len(cnt) == 1:
            uf.union(f"e:{email}", f"gh:{next(iter(cnt))}", "squash_pr")
        else:
            squash_conflicts.append((email, dict(cnt)))

    name_nodes = collections.defaultdict(set)
    for z, name in zname.items():
        name_nodes[norm(name)].add(z)
    for login in logins:
        if profiles.get(login, {}).get("name"):
            name_nodes[norm(profiles[login]["name"])].add(f"gh:{login}")
    for name, emails in git_names.items():
        name_nodes[name].update(f"e:{e}" for e in emails)
    for name, nodes in name_nodes.items():
        if len(name.split()) >= 2 and len(nodes) >= 2:
            nodes = sorted(nodes)
            for x in nodes[1:]:
                uf.union(nodes[0], x, "name_exact")

    # ---------- hand-reviewed overrides ----------
    def resolve(key):
        """Look up the graph nodes that an override key refers to.

        Args:
            key: A string of the form ``kind:value``. The kinds are ``zulip_name``,
                ``gh`` (a login) and ``git_name`` (an author name as written in git).

        Returns:
            The node identifiers matching the key. The list is empty if none match.

        Raises:
            ValueError: If the kind is unknown.
        """
        kind, _, val = key.partition(":")
        if kind == "zulip_name":
            return [z for z, n in zname.items() if n == val]
        if kind == "gh":
            uf.add(f"gh:{val}")
            return [f"gh:{val}"]
        if kind == "git_name":
            return [f"e:{e}" for e, names in email_display.items() if val in names]
        raise ValueError(f"unknown override key {key!r}")

    nonhuman_nodes, applied, skipped = set(), 0, []
    overrides = Path(args.overrides)
    if overrides.exists():
        with overrides.open() as f:
            for o in csv.DictReader(f):
                a = resolve(o["a"])
                b = resolve(o["b"]) if o["b"] else []
                if not a or (o["decision"] == "merge" and not b):
                    skipped.append((o["a"], o["b"], "unresolved key"))
                elif o["decision"] == "nonhuman":
                    nonhuman_nodes.update(a)
                    applied += 1
                elif o["decision"] == "merge" and RANK[o["confidence"]] >= RANK[args.min_confidence]:
                    for x in a + b:
                        uf.union(a[0], x, f"manual_{o['confidence']}")
                    applied += 1
                else:
                    skipped.append((o["a"], o["b"], f"confidence {o['confidence']} < {args.min_confidence}"))
    print(f"overrides applied {applied}, skipped {len(skipped)}: {skipped}", flush=True)

    # ---------- persons ----------
    comps = collections.defaultdict(set)
    for x in list(uf.parent):
        comps[uf.find(x)].add(x)
    persons = []
    for nodes in comps.values():
        z = sorted(x for x in nodes if x.startswith("z:"))
        g = sorted(x[3:] for x in nodes if x.startswith("gh:"))
        e = sorted(x[2:] for x in nodes if x.startswith("e:"))
        if not z and not g and not any(email_display.get(x) for x in e):
            continue  # an email seen only as a visible Zulip email, with no other identity
        display = (zname[z[0]] if z else
                   next((profiles[l]["name"] for l in g if profiles.get(l, {}).get("name")), None) or
                   (email_display[e[0]].most_common(1)[0][0] if e and email_display.get(e[0]) else
                    (g[0] if g else "?")))
        flag = "NONHUMAN" if nodes & nonhuman_nodes else ("MULTIPLE_ZULIP_ACCOUNTS" if len(z) > 1 else "")
        persons.append({"nodes": nodes, "zulip": z, "gh": g, "emails": e, "display": display, "flag": flag,
                        "reasons": sorted(set().union(*(uf.why.get(x, set()) for x in nodes)))})
    persons.sort(key=lambda p: norm(p["display"]))
    pid_of = {}
    for i, p in enumerate(persons, 1):
        p["pid"] = f"P{i:03d}"
        for x in p["nodes"]:
            pid_of[x] = p["pid"]
    nonhuman_pids = {p["pid"] for p in persons if p["flag"] == "NONHUMAN"}

    # ---------- weak evidence (recorded, not merged) ----------
    cands = []
    by_key = collections.defaultdict(set)
    for p in persons:
        for n in {p["display"]} | {zname[z] for z in p["zulip"]} | {profiles.get(l, {}).get("name") or ""
                                                                   for l in p["gh"]}:
            t = norm(n).split()
            if len(t) >= 2:
                by_key[(t[0][0], t[-1])].add((p["pid"], n))
    for s in by_key.values():
        pids = {x[0] for x in s}
        if len(pids) > 1:
            cands.append({"kind": "name_fuzzy", "pids": "|".join(sorted(pids)),
                          "evidence": "; ".join(sorted(n for _, n in s))})
    for z, n in zname.items():
        flat = norm(n).replace(" ", "")
        for login in logins:
            if len(flat) >= 6 and login.lower() == flat and pid_of.get(z) != pid_of.get(f"gh:{login}"):
                cands.append({"kind": "name_fuzzy", "pids": f"{pid_of.get(z)}|{pid_of.get(f'gh:{login}')}",
                              "evidence": f"zulip '{n}' ~ login '{login}'"})
    pr_author = {pr["number"]: (pr["user"]["login"], ts(pr["created_at"]))
                 for pr in gh["pulls"] if not is_gh_bot(pr["user"])}
    mention = collections.defaultdict(lambda: collections.defaultdict(set))
    for m in zmsgs:
        t = dt.datetime.fromtimestamp(m["timestamp"], dt.UTC)
        for num in {int(x) for x in PR_REF.findall(m["content"])}:
            if num in pr_author and dt.timedelta(0) <= t - pr_author[num][1] <= dt.timedelta(hours=24):
                mention[f"z:{m['sender_id']}"][pr_author[num][0]].add(num)
    for z, d in mention.items():
        tot = sum(len(v) for v in d.values())
        for login, prs in d.items():
            if len(prs) >= 2 and len(prs) / tot >= 0.5 and pid_of.get(z) != pid_of.get(f"gh:{login}"):
                cands.append({"kind": "pr_mention", "pids": f"{pid_of.get(z)}|{pid_of.get(f'gh:{login}')}",
                              "evidence": f"zulip '{zname[z]}' mentioned {len(prs)}/{tot} fresh PRs by '{login}'"})
    for email, cnt in squash_conflicts:
        cands.append({"kind": "squash_conflict",
                      "pids": "|".join(sorted({pid_of.get(f"gh:{l}") or "?" for l in cnt})),
                      "evidence": f"email {email} squash-merged PRs by {cnt}"})

    # ---------- events ----------
    events = []
    def ev(t, node, source, kind, ref):
        """Record one event for the person who owns a node, if that person is human.

        Args:
            t: Event time as a timezone-aware ``datetime``.
            node: Node identifier, prefixed ``z:``, ``gh:`` or ``e:``.
            source: Channel: ``"zulip"``, ``"github"`` or ``"git"``.
            kind: Event kind, such as ``"message"`` or ``"commit"``.
            ref: Reference to the underlying item, such as a message id, a PR number or
                a commit hash.
        """
        p = pid_of.get(node)
        if p and p not in nonhuman_pids:
            events.append((t.isoformat(), p, source, kind, ref))
    for m in zmsgs:
        ev(dt.datetime.fromtimestamp(m["timestamp"], dt.UTC), f"z:{m['sender_id']}", "zulip", "message",
           m["id"])
    for it in gh["issues_and_prs"]:
        if not is_gh_bot(it["user"]):
            ev(ts(it["created_at"]), f"gh:{it['user']['login']}", "github",
               "pr_opened" if "pull_request" in it else "issue_opened", it["number"])
    for pr in gh["pulls"]:
        if pr.get("merged_at") and not is_gh_bot(pr["user"]):
            ev(ts(pr["merged_at"]), f"gh:{pr['user']['login']}", "github", "pr_merged", pr["number"])
    for c in gh["issue_comments"]:
        if not is_gh_bot(c["user"]):
            ev(ts(c["created_at"]), f"gh:{c['user']['login']}", "github", "issue_comment",
               c["issue_url"].rsplit("/", 1)[-1])
    for c in gh["pr_review_comments"]:
        if not is_gh_bot(c["user"]):
            ev(ts(c["created_at"]), f"gh:{c['user']['login']}", "github", "review_comment",
               c["pull_request_url"].rsplit("/", 1)[-1])
    for e in gh["issue_events"]:
        if e["event"] == "assigned" and e.get("assignee") and not is_gh_bot(e["assignee"]):
            ev(ts(e["created_at"]), f"gh:{e['assignee']['login']}", "github", "task_assigned",
               (e.get("issue") or {}).get("number"))
    for c in commits:
        for _, email in [(c["name"], c["email"])] + c["coauthors"]:
            ev(ts(c["adate"]), f"e:{email}", "git", "commit" if email == c["email"] else "coauthor",
               f"{c['sha'][:10]} fp={int(c['first_parent'])} cdate={c['cdate'][:10]}")
    events.sort()
    write_csv(priv / "events.csv", ["utc", "person_id", "source", "kind", "ref"], events)
    print(f"events {len(events)} -> private/events.csv", flush=True)

    nev = collections.Counter(e[1] for e in events)
    write_csv(priv / "identity_map.csv",
              ["person_id", "display_name", "zulip_ids", "zulip_names", "github_logins", "github_profile_names",
               "git_emails", "git_names", "linked_by", "flag", "n_events"],
              [[p["pid"], p["display"], " ".join(z[2:] for z in p["zulip"]), "; ".join(zname[z] for z in p["zulip"]),
                " ".join(p["gh"]), "; ".join(profiles.get(l, {}).get("name") or "" for l in p["gh"]),
                " ".join(x for x in p["emails"] if x in email_display),
                "; ".join(sorted({n for x in p["emails"] for n in email_display.get(x, {})})),
                ",".join(p["reasons"]) or "single_source", p["flag"],
                nev[p["pid"]]] for p in persons])
    write_csv(priv / "identity_candidates.csv", ["kind", "pids", "evidence"],
              [[c["kind"], c["pids"], c["evidence"]] for c in cands])
    print(f"persons {len(persons)}; uncertain candidates {len(cands)}", flush=True)

    # ---------- weekly counts by channel (direct actions only; weeks split at window edges) ----------
    weekly = collections.defaultdict(lambda: collections.defaultdict(set))
    first_seg = {}
    for t, p, src, kind, _ in events:
        if kind in DIRECT_KINDS:
            d = dt.date.fromisoformat(t[:10])
            key = (week_start(d), window_part(d))
            weekly[key][src].add(p)
            weekly[key]["any"].add(p)
            if src in ("github", "git"):
                weekly[key]["code"].add(p)
            first_seg.setdefault(p, key)
    dates = [dt.date.fromisoformat(t[:10]) for t, _, _, kind, _ in events if kind in DIRECT_KINDS]
    rows = []
    for wk, part, lo, hi in week_segments(min(dates), max(dates)):
        s = weekly.get((wk, part), {})
        z, code, anyp = s.get("zulip", set()), s.get("code", set()), s.get("any", set())
        rows.append({"iso_week": iso_week_label(wk), "week_start": wk.isoformat(),
                     "seg_start": lo.isoformat(), "seg_end": hi.isoformat(), "days": (hi - lo).days + 1,
                     "in_main_window": int(part == "main"),
                     "active_any": len(anyp), "zulip": len(z), "github_or_git": len(code),
                     "both": len(z & code), "zulip_only": len(z - code), "code_only": len(code - z),
                     "new_any": sum(1 for p in anyp if first_seg[p] == (wk, part))})
    with (outdir / f"combined_weekly{args.tag}.csv").open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)

    # ---------- window totals ----------
    def window(lo, hi):
        """Count the distinct people active in an inclusive date range, by channel.

        Args:
            lo: First date of the range (inclusive).
            hi: Last date of the range (inclusive).

        Returns:
            A dict with the keys ``people_any``, ``zulip``, ``github_or_git``, ``both``,
            ``zulip_only``, ``code_only``, ``commit_authors_incl_coauthors``,
            ``pr_authors_merged`` and ``task_assignees``.
        """
        ch = collections.defaultdict(set)
        for t, p, src, kind, _ in events:
            if lo <= dt.date.fromisoformat(t[:10]) <= hi:
                ch[kind].add(p)
                if kind in DIRECT_KINDS:
                    ch[src].add(p)
        z, code = ch["zulip"], ch["github"] | ch["git"]
        return {"people_any": len(z | code), "zulip": len(z), "github_or_git": len(code), "both": len(z & code),
                "zulip_only": len(z - code), "code_only": len(code - z),
                "commit_authors_incl_coauthors": len(ch["commit"] | ch["coauthor"]),
                "pr_authors_merged": len(ch["pr_merged"]), "task_assignees": len(ch["task_assigned"])}
    humans = [p for p in persons if p["pid"] not in nonhuman_pids]
    summary = {
        "sources": {"zulip": Path(args.zulip).name, "github": Path(args.github).name, "git_ref": args.ref,
                    "git_commits": len(commits), "git_first_parent": len(first_parent)},
        "min_confidence_for_manual_merges": args.min_confidence,
        "persons_total": len(humans),
        "nonhuman_accounts_excluded": len(nonhuman_pids) + len(agents_seen),   # overrides + common.GIT_AI_AGENTS
        "persons_by_link": collections.Counter(",".join(p["reasons"]) or "single_source" for p in humans),
        "persons_by_sources": collections.Counter(
            "+".join(s for s, k in (("zulip", p["zulip"]), ("github", p["gh"]),
                                    ("git", [x for x in p["emails"] if x in email_display])) if k) for p in humans),
        "uncertain_candidates": len(cands),
        "main_window": window(MAIN_START, MAIN_END),
        "after_completion": window(MAIN_END + dt.timedelta(days=1), dt.date.max),
        "all": window(dt.date.min, dt.date.max),
    }
    (outdir / f"combined_summary{args.tag}.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps({k: summary[k] for k in ("persons_total", "main_window")}, indent=1),
          flush=True)


if __name__ == "__main__":
    main()
