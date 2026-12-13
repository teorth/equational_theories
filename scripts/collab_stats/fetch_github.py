#!/usr/bin/env python3
"""Step 1b: download issue/PR data for a GitHub repo through repo-wide list endpoints (needs `gh auth`).

Writes one JSONL file per resource into --out, 100 items per API page:
  issues_and_prs.jsonl      issues and PRs (GitHub's issues endpoint includes PRs)
  pulls.jsonl               PRs with merge information (merged_at, merge_commit_sha, merged_by)
  issue_comments.jsonl      comments on issues and PRs
  pr_review_comments.jsonl  code-review comments
  issue_events.jsonl        labels, assignments, closes, merges, ... (assignments = claim-bot actions)
plus MANIFEST.json (repo, times, item counts). Pages are written to <name>.jsonl.partial and renamed when
complete; a rerun skips completed resources and restarts an interrupted one from page 1.
About 100 API calls for teorth/equational_theories (Dec 2026).
"""
import argparse
import datetime as dt
import json
import subprocess
import sys
from pathlib import Path

RESOURCES = [  # name, endpoint under repos/{repo}, extra query
    ("issues_and_prs", "issues", "state=all&sort=created&direction=asc"),
    ("pulls", "pulls", "state=all&sort=created&direction=asc"),
    ("issue_comments", "issues/comments", "sort=created&direction=asc"),
    ("pr_review_comments", "pulls/comments", "sort=created&direction=asc"),
    ("issue_events", "issues/events", ""),
]


def now():
    """Return the current UTC time as an ISO 8601 string.

    Returns:
        A timestamp such as ``"2026-12-12T10:00:00.000000+00:00"``.
    """
    return dt.datetime.now(dt.UTC).isoformat()


def gh_page(path):
    """Fetch one page of a GitHub REST endpoint through the ``gh`` CLI.

    Args:
        path: API path relative to ``api.github.com``, including any query string.

    Returns:
        The decoded JSON response. For list endpoints this is a list of items.

    Raises:
        RuntimeError: If ``gh api`` exits with a non-zero status.
    """
    r = subprocess.run(["gh", "api", "-H", "Accept: application/vnd.github+json", path],
                       check=False, capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError(f"gh api {path} failed: {r.stderr.strip()}")
    return json.loads(r.stdout)


def pull(repo, name, endpoint, query, outdir):
    """Download every page of one resource into ``<outdir>/<name>.jsonl``.

    Pages are written to ``<name>.jsonl.partial`` and renamed once the resource is
    complete. If the final file already exists, the resource is skipped.

    Args:
        repo: Repository in ``owner/name`` form.
        name: Output file stem, for example ``"pulls"``.
        endpoint: Endpoint path under ``repos/{repo}``.
        query: Extra query string, without the paging parameters. May be empty.
        outdir: Directory for the output files.

    Returns:
        The number of items written, or ``None`` if the resource was already complete.

    Raises:
        RuntimeError: If a page request fails. The partial file is left in place.
    """
    final = outdir / f"{name}.jsonl"
    if final.exists():
        print(f"[{name}] already complete, skipping", flush=True)
        return None
    partial = final.with_name(final.name + ".partial")
    total, page = 0, 1
    with partial.open("w") as f:
        while True:
            sep = "&" if query else ""
            items = gh_page(f"repos/{repo}/{endpoint}?{query}{sep}per_page=100&page={page}")
            for it in items:
                f.write(json.dumps(it) + "\n")
            f.flush()
            total += len(items)
            print(f"[{name}] page {page}: +{len(items)} (total {total})", flush=True)
            if len(items) < 100:
                break
            page += 1
    partial.rename(final)
    print(f"[{name}] done: {total} items -> {final}", flush=True)
    return total


def main():
    """Download all GitHub resources and record them in ``MANIFEST.json``.

    Command-line options: ``--repo`` (default ``teorth/equational_theories``) and
    ``--out`` (default ``github_<today>``). The manifest is updated after each
    resource, so an interrupted run can be resumed.
    """
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--repo", default="teorth/equational_theories")
    ap.add_argument("--out", default=f"github_{dt.date.today().isoformat()}")
    args = ap.parse_args()
    outdir = Path(args.out)
    outdir.mkdir(parents=True, exist_ok=True)

    manifest_path = outdir / "MANIFEST.json"
    manifest = (json.loads(manifest_path.read_text()) if manifest_path.exists() else
                {"repo": args.repo, "started_utc": now(), "resources": {}})
    for i, (name, endpoint, query) in enumerate(RESOURCES, 1):
        print(f"== resource {i}/{len(RESOURCES)}: {name}", flush=True)
        try:
            n = pull(args.repo, name, endpoint, query, outdir)
        except RuntimeError as e:
            print(f"[{name}] ERROR: {e}", file=sys.stderr, flush=True)
            manifest["resources"][name] = {"status": "error", "error": str(e)}
        else:
            if n is not None:
                manifest["resources"][name] = {"status": "complete", "items": n, "finished_utc": now()}
        manifest_path.write_text(json.dumps(manifest, indent=2) + "\n")
    done = sum(r.get("status") == "complete" for r in manifest["resources"].values())
    print(f"resources complete: {done}/{len(RESOURCES)}", flush=True)


if __name__ == "__main__":
    main()
