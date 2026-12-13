#!/usr/bin/env python3
"""Step 5: BB(5) comparison series -- undecided machines over time, from bbchallenge's index repo.

Input : a clone of https://github.com/bbchallenge/bbchallenge-undecided-index (pin the commit; see README).
        bb5_undecided_index is a sorted list of big-endian uint32 indices into the seed database,
        so the number of undecided machines in a version = file size / 4.
Output: bb5_undecided_series.csv, one row per committed version of the index, plus a completion row.

Seed database: 88,664,064 holdouts (BB(5) paper, arXiv 2509.12337, Sec. 3); launch March 2022 (Sec. 1.1).
The repo's last version is 2 May 2024 (2,833 machines). Completion (2 July 2024) is dated only by the URL
of the announcement the paper cites, so that row is appended and marked 'completion'. Versions that undo
a buggy decider are kept and marked 'rollback'; a commit in which the file is absent is 'not_an_observation'.
"""
import argparse
import csv
import subprocess
from pathlib import Path

SEED = 88_664_064
INDEX = "bb5_undecided_index"


def git(repo, *args, check=True):
    """Run a git command in a repository.

    Args:
        repo: Path to the repository.
        *args: Arguments passed to git after ``-C <repo>``.
        check: If True, raise an error on a non-zero exit status.

    Returns:
        The completed process. Its ``stdout`` is text.

    Raises:
        subprocess.CalledProcessError: If ``check`` is True and git fails.
    """
    return subprocess.run(["git", "-C", str(repo), *args], capture_output=True, text=True, check=check)


def main():
    """Write the BB(5) undecided-machine series to a CSV file.

    Positional arguments: ``repo`` (a clone of the index repository) and ``out``
    (the CSV path). Each commit that touches the index contributes one row, and a
    completion row is appended at the end.
    """
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("repo", help="clone of bbchallenge-undecided-index")
    ap.add_argument("out", help="output CSV")
    args = ap.parse_args()

    log = git(args.repo, "log", "--reverse", "--format=%H%x1f%cI%x1f%s", "--", INDEX).stdout
    rows = []
    for line in log.strip().split("\n"):
        sha, when, subject = line.split("\x1f")
        r = git(args.repo, "cat-file", "-s", f"{sha}:{INDEX}", check=False)
        n = int(r.stdout) // 4 if r.returncode == 0 else 0
        low = subject.lower()
        status = ("not_an_observation" if n == 0 else
                  "rollback" if "roll" in low or "un-appl" in low else "index_version")
        rows.append({"datetime": when, "date": when[:10], "undecided": n,
                     "fraction_decided": round(1 - n / SEED, 6) if n else "", "status": status,
                     "source": f"bbchallenge-undecided-index@{sha[:10]}", "note": subject[:160]})
    rows.append({"datetime": "2024-07-02", "date": "2024-07-02", "undecided": 0, "fraction_decided": 1.0,
                 "status": "completion",
                 "source": "bbchallenge announcement (URL slug cited in arXiv 2509.12337 Sec. 1.1)",
                 "note": "Coq proof of BB(5) complete"})
    with Path(args.out).open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)
    print(f"{len(rows)} rows -> {args.out}", flush=True)


if __name__ == "__main__":
    main()
