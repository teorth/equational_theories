#!/usr/bin/env python3
"""Step 7: check every number quoted in the R1.15 text against the data, and check the text itself.

For each quoted figure the script does two things:
  1. computes its value from the pipeline outputs, the transcribed inputs or the raw dumps, and checks
     that the value is still consistent with the wording (e.g. "about 50 more days" must lie in 45-55);
  2. checks that the paper still contains the literal phrase that quotes it. The paper is read from
     --paper (the paper repository root): paper/project.tex and paper/referee reports/response.tex.
     LaTeX markup is removed first (math $, {,}, \\num{}, \\sim, \\%), so "$10{,}800$" matches "10,800" and "\\num{10800}" matches "10800".

Writes <statsdir>/paper_numbers.json: for each quoted figure, the value, the phrase, whether the phrase
is in the paper, and where the value comes from. Exits non-zero if any check fails, so a rerun on changed
data, or an edit to the text, flags what needs updating.
"""
import argparse
import csv
import datetime as dt
import json
import re
from pathlib import Path

from bb5_index_series import SEED as BB5_SEED
from common import MAIN_START, ZULIP_BOTS

D = dt.date.fromisoformat
GRAPH = 4694 * 4693        # ordered pairs of distinct laws (the paper's 22,028,942)
PAPER_FILES = ("paper/project.tex", "paper/referee reports/response.tex")


def read_csv(path):
    """Read a CSV file into a list of row dictionaries.

    Args:
        path: Path to the CSV file.

    Returns:
        One dict per data row, keyed by the header row.
    """
    with Path(path).open(newline="") as f:
        return list(csv.DictReader(f))


def tex_plain(src):
    """Convert LaTeX source to plain text, as it reads on the page.

    Comments are removed. Markup that would break a phrase search is stripped: the
    dollar signs and braces of math mode, the ``{,}`` digit separator, ``\\num{...}``
    (replaced by its argument), ``\\sim`` (rendered as ``~``), ``\\%`` (rendered as
    ``%``) and ``\\,``. Line breaks become single spaces.

    Args:
        src: LaTeX source text.

    Returns:
        The plain text, with runs of whitespace collapsed to single spaces.
    """
    lines = [re.sub(r"(?<!\\)%.*", "", line) for line in src.splitlines()]   # drop comments
    s = " ".join(lines)
    s = s.replace("\\%", "%").replace("\\sim", "@SIM@").replace("{,}", ",")
    s = re.sub(r"\\num\{([^}]*)\}", r"\1", s)
    s = s.replace("$", "").replace("{", "").replace("}", "").replace("\\,", "")
    s = re.sub(r"@SIM@\s*", "~", s)
    return " ".join(s.split())


def main():
    """Check every quoted number and phrase, and write ``paper_numbers.json``.

    Options: ``--statsdir`` (default ``collab_stats``), ``--zulip``, ``--github``,
    ``--paper`` (the paper repository root, required) and ``--inputs`` (default: the
    ``inputs/`` directory beside this file).

    Raises:
        SystemExit: If any value check or phrase check fails.
    """
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--statsdir", default="collab_stats")
    ap.add_argument("--zulip", required=True)
    ap.add_argument("--github", required=True)
    ap.add_argument("--paper", required=True, help="root of the paper repository (equational_theories)")
    ap.add_argument("--inputs", default=str(Path(__file__).resolve().parent / "inputs"))
    args = ap.parse_args()
    stats, inputs = Path(args.statsdir), Path(args.inputs)

    paper_text = " ".join(tex_plain((Path(args.paper) / f).read_text(encoding="utf-8"))
                          for f in PAPER_FILES)

    zs = json.loads((stats / "zulip_summary.json").read_text())["main"]
    cs = json.loads((stats / "combined_summary.json").read_text())["main_window"]
    weekly = [r for r in read_csv(stats / "combined_weekly.csv") if r["in_main_window"] == "1"]
    series = read_csv(stats / "dashboard_series.csv")
    readme = {r["date"]: r for r in read_csv(inputs / "readme_dashboard_oct2024.csv")}
    bb5 = read_csv(stats / "bb5_undecided_series.csv")

    out, failures = [], []

    def q(key, value, literal, ok, source):
        """Record one quoted figure and check it.

        A figure passes only if its value is consistent with the wording and its phrase
        appears in the paper. Each result is appended to the enclosing ``out`` list, and
        each failure is recorded in the enclosing ``failures`` list.

        Args:
            key: Short identifier of the figure, used in the output and in error messages.
            value: The computed value.
            literal: The phrase as it must appear in the plain text of the paper.
            ok: Whether ``value`` is consistent with the wording.
            source: Where the value comes from, for the output file.
        """
        present = literal in paper_text
        out.append({"key": key, "value": value, "phrase_in_paper": literal, "in_paper": present,
                    "value_ok": bool(ok), "source": source})
        if not ok:
            failures.append(key + " (value)")
        if not present:
            failures.append(key + " (phrase not in paper)")

    # ---- participants (paper: "Participation and progress") ----
    q("people_active", cs["people_any"], "135 people participated", cs["people_any"] == 135,
      "combined_summary.json")
    q("zulip_posters", cs["zulip"], "111 posted", cs["zulip"] == 111, "combined_summary.json")
    q("zulip_messages", zs["messages"], "about 10800 messages", abs(zs["messages"] - 10800) <= 50,
      "zulip_summary.json")
    q("code_people", cs["github_or_git"], "66 were active on GitHub or git",
      cs["github_or_git"] == 66, "combined_summary.json")
    q("both_channels", cs["both"], "with 42 doing both", cs["both"] == 42, "combined_summary.json")
    q("commit_authors", cs["commit_authors_incl_coauthors"], "52 authors or co-authors of commits",
      cs["commit_authors_incl_coauthors"] == 52, "combined_summary.json")
    q("merged_pr_authors", cs["pr_authors_merged"], "48 authors of merged pull requests",
      cs["pr_authors_merged"] == 48, "combined_summary.json")
    q("top10_share", zs["top10_share"], "wrote two thirds of the messages", 0.62 <= zs["top10_share"] <= 0.70,
      "zulip_summary.json")
    q("median_weeks_active", zs["median_weeks_active"], "posted in only two weeks",
      zs["median_weeks_active"] == 2, "zulip_summary.json")

    cum, cum_by = 0, {}
    for r in weekly:
        cum += int(r["new_any"])
        cum_by[r["week_start"]] = cum
    by = {r["week_start"]: r for r in weekly}
    first4 = int(by["2024-09-23"]["active_any"])
    q("active_first_four_days", first4, "There were 55 participants in the first four days", first4 == 55,
      "combined_weekly.csv, 26-29 Sep segment")
    early_nov = cum_by["2024-10-28"]
    q("cumulative_by_early_november", early_nov, "109 had joined by early November 2024",
      early_nov == 109, "combined_weekly.csv, cumulative new_any through week of 28 Oct-3 Nov")
    late_nov = int(by["2024-11-18"]["active_any"])
    q("weekly_late_november", late_nov, "fell to 25 by late November", late_nov == 25,
      "combined_weekly.csv")
    jan = [int(r["active_any"]) for r in weekly if r["week_start"] >= "2025-01-06" and int(r["days"]) == 7]
    q("weekly_from_january_range", [min(jan), max(jan)], "ranged from 4 to 20 from January 2025 onwards",
      (min(jan), max(jan)) == (4, 20), "combined_weekly.csv, full weeks from 6 Jan 2025")
    oct8_w, nov18_w = int(by["2024-10-07"]["active_any"]), late_nov
    q("participation_halved_oct_to_nov", [oct8_w, nov18_w], "weekly participation halved",
      0.4 <= nov18_w / oct8_w <= 0.65, "combined_weekly.csv, weeks of 7 Oct and 18 Nov")

    # ---- resolution of the graph ----
    oct4 = int(readme["2024-10-04"]["open"])
    q("open_oct4", oct4, "roughly 1.1 million implications remained open", 1.0e6 <= oct4 <= 1.2e6,
      "inputs/readme_dashboard_oct2024.csv")
    oct6 = int(readme["2024-10-06"]["open"])
    q("open_oct6", oct6, "about 1000 remained", 900 <= oct6 <= 1100, "inputs/readme_dashboard_oct2024.csv")
    # The README gives the unconjectured count for Oct 8 only; the dashboard series starts on Oct 9.
    # Check: the README value equals the Oct 9 dashboard value, and both match the wording.
    unc_oct8 = int(readme["2024-10-08"]["unconjectured"])
    unc_oct9 = int(next(r for r in series if r["date"] == "2024-10-09")["general_conj_no_conjecture"])
    q("unconjectured_oct8", unc_oct8, "fell from 732 on 8 October", unc_oct8 == unc_oct9 == 732,
      "inputs/readme_dashboard_oct2024.csv (Oct 8), equal to dashboard_series.csv (Oct 9)")
    zero_unconj = next(r["date"] for r in series if int(r["general_conj_no_conjecture"]) == 0)
    q("unconjectured_zero_date", zero_unconj, "to zero on 21 November 2024", zero_unconj == "2024-11-21",
      "dashboard_series.csv")
    zero_open = next(r["date"] for r in series if int(r["general_open"]) == 0)
    q("formal_zero_date", zero_open, "on 14 April 2025", zero_open == "2025-04-14", "dashboard_series.csv")
    final_phase = (D(zero_open) - D(zero_unconj)).days
    q("final_formalization_days", final_phase, "in the nearly five months that followed", 135 <= final_phase <= 152,
      "dashboard_series.csv, 21 Nov 2024 to 14 Apr 2025")

    # ---- long tail ----
    oct5 = int(readme["2024-10-05"]["open"])
    q("resolved_fraction_oct5", round(1 - oct5 / GRAPH, 5), "More than 99.5%", 1 - oct5 / GRAPH > 0.995,
      "inputs/readme_dashboard_oct2024.csv (open count is an upper bound)")
    day = (D("2024-10-05") - MAIN_START).days
    q("day_of_99_5", day, "within nine days of the launch", day == 9, "date arithmetic (5 Oct 2024)")
    informal = (D(zero_unconj) - D("2024-10-05")).days
    formal = (D(zero_open) - D("2024-10-05")).days
    q("tail_days_informal", informal, "about 50 more days", 45 <= informal <= 55, "date arithmetic (47 days)")
    q("tail_days_formal", formal, "about 190 more days", 185 <= formal <= 195, "date arithmetic (191 days)")
    obs = [r for r in bb5 if r["status"] in ("index_version", "rollback")]
    seed = BB5_SEED
    first_below = next(r["date"] for r in obs if int(r["undecided"]) / seed < 0.005)
    q("bb5_first_below_half_percent", first_below, "machines in April 2023", first_below[:7] == "2023-04",
      "bb5_undecided_series.csv (9 Apr 2023)")
    # The seed count is a published constant (arXiv 2509.12337, Sec. 3), not derivable from the index repo:
    # bb5_undecided_series.csv's fraction_decided is itself computed from this constant, so back-calculating
    # it would be circular. It is imported from bb5_index_series.py so both scripts use one value; the check
    # confirms the phrase only.
    q("bb5_seed_database", seed, "88664064 machines", True,
      "arXiv 2509.12337 Sec. 3 (constant, bb5_index_series.SEED)")
    months_after_launch = (D(first_below).year - 2022) * 12 + D(first_below).month - 3
    q("bb5_months_launch_to_threshold", months_after_launch, "about 13 months after launch",
      months_after_launch == 13, "launch month (March 2022) from arXiv 2509.12337 Sec. 1.1")
    done = D(next(r["date"] for r in bb5 if r["status"] == "completion"))
    months_to_done = (done.year - D(first_below).year) * 12 + done.month - D(first_below).month
    q("bb5_months_threshold_to_completion", months_to_done, "another 15 months later",
      months_to_done == 15, "completion row of bb5_undecided_series.csv")

    # ---- finite case: 677 => 255 ----
    fin = [r for r in series if r.get("finite_open")]
    q("finite_first_snapshot", fin[0]["date"], "from 19 November 2024",
      fin[0]["date"] == "2024-11-19", "dashboard_series.csv")
    finite_two = next(r["date"] for r in fin if int(r["finite_open"]) == 2)
    q("finite_two_remaining", finite_two, "all but two implications had been formalized by 13 December 2024",
      finite_two == "2024-12-13" and all(int(r["finite_open"]) == int(r["finite_conj_no_conjecture"]) == 2
                                         for r in fin if r["date"] >= finite_two),
      "dashboard_series.csv")
    conj2 = next(r["date"] for r in fin if int(r["finite_conj_no_conjecture"]) == 2)
    gh = {}
    with (Path(args.github) / "issues_and_prs.jsonl").open() as f:
        for line in f:
            it = json.loads(line)
            if it["number"] == 1538:
                gh[it["number"]] = it
    submitted = gh[1538]["created_at"][:10]
    q("counterexample_submitted", submitted, "submitted in December 2026 by a contributor new to the project",
      submitted[:7] == "2026-12", "GitHub issue #1538 (7 Dec 2026)")
    gap = (D(submitted) - D(conj2)).days
    q("gap_days", gap, "Over the course of two years", 700 <= gap <= 760,
      f"from {conj2} (only 677=>255 and its dual unresolved, dashboard_series.csv) to {submitted}")
    finder = gh[1538]["user"]["login"]
    idmap = {r["person_id"]: r for r in read_csv(stats / "private" / "identity_map.csv")}
    pid = next(k for k, r in idmap.items() if finder in r["github_logins"].split())
    first = min(r["utc"][:10] for r in read_csv(stats / "private" / "events.csv") if r["person_id"] == pid)
    q("finder_new_to_project", first, "by a contributor new to the project", first == submitted,
      "private/events.csv: the finder's first event on Zulip, GitHub or git is the issue itself")
    lo, hi = D("2024-12-08"), D(submitted) - dt.timedelta(days=1)  # thread window: 8 Dec 2024 .. day before #1538
    msgs, people = 0, set()
    with Path(args.zulip).open() as f:
        for line in f:
            m = json.loads(line)
            d = dt.datetime.fromtimestamp(m["timestamp"], dt.UTC).date()
            if m["subject"].startswith("FINITE: 677") and lo <= d <= hi and m["sender_email"] not in ZULIP_BOTS:
                msgs += 1
                people.add(m["sender_id"])
    q("thread_messages_in_gap", msgs, "over 800 messages from 34 participants", msgs > 800,
      "Zulip topic 'FINITE: 677 -> 255', 8 Dec 2024 - 6 Dec 2026")
    q("thread_participants_in_gap", len(people), "over 800 messages from 34 participants", len(people) == 34,
      "same")

    (stats / "paper_numbers.json").write_text(json.dumps(out, indent=2) + "\n")
    print(f"{len(out)} quoted numbers checked; {len(failures)} failing -> {stats / 'paper_numbers.json'}",
          flush=True)
    if failures:
        raise SystemExit(f"text or data no longer matches for: {failures}")


if __name__ == "__main__":
    main()
