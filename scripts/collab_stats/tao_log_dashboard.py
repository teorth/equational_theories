#!/usr/bin/env python3
"""Step 4: extract the dashboard tables Terence Tao pasted into his personal log on the repo wiki.

Input : Terence-Tao's-personal-log.md from a checkout of
        https://github.com/teorth/equational_theories.wiki.git (pin the commit; see README)
Output: dashboard_series.csv, one row per dated log entry that contains dashboard tables.

Each entry has up to four 5-column tables, always in this order:
  general        proven:      expl_true, impl_true, expl_false, impl_false, open ("No proof")
  general_conj   conjectured: same four, then no_conjecture (open and not even conjectured)
  finite, finite_conj         the same two tables restricted to finite magmas (from Nov 19 2024)
Validation: the general and finite proven tables must each sum to 4694^2 = 22,033,636 (the dashboard
counts the diagonal). Each conjectured table covers only the unresolved implications, so general_conj_total
must equal general_open and finite_conj_total must equal finite_open.
"""
import argparse
import csv
import datetime as dt
import re
from pathlib import Path

TOTAL = 4694 ** 2
MONTHS = {m: i for i, m in enumerate(["Jan", "Feb", "Mar", "Apr", "May", "Jun",
                                      "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"], 1)}
HEADING = re.compile(r"^#+\s*Day\s+(\d+)\s*\(([^)]*)\)", re.MULTILINE)
TABLE = re.compile(r"(?:^\|.*\|[ \t]*\n){3,}", re.MULTILINE)   # [ \t], not \s: a blank line must end a table
RULE = re.compile(r"^\|[\s\-|:]+\|$")
NAMES = ["general", "general_conj", "finite", "finite_conj"]


def parse_date(s):
    """Parse a log date heading such as ``"Oct 9, 2024"``, independent of locale.

    Args:
        s: Date text in ``Mon D, YYYY`` form. Extra whitespace is ignored.

    Returns:
        The corresponding ``datetime.date``.

    Raises:
        AttributeError: If ``s`` does not match the expected form.
    """
    mon, day, year = re.fullmatch(r"([A-Z][a-z]{2})[a-z]*\.?\s+(\d+),\s*(\d{4})", " ".join(s.split())).groups()
    return dt.date(int(year), MONTHS[mon], int(day))


def tables_in(body):
    """Extract the five-column numeric tables from one log entry.

    Args:
        body: Text of one day's entry.

    Returns:
        A list of ``(header, values)`` pairs. ``header`` is the lower-cased header row
        and ``values`` is a list of five integers. Tables without a numeric data row
        are skipped.
    """
    out = []
    for t in TABLE.finditer(body):
        lines = [l for l in t.group(0).strip().split("\n") if not RULE.match(l)]
        if len(lines) < 2:
            continue
        header = [c.strip().lower() for c in lines[0].strip("|").split("|")]
        values = [c.strip().replace(",", "") for c in lines[1].strip("|").split("|")]
        if len(values) == 5 and all(re.fullmatch(r"\d+", v) for v in values):
            out.append((header, [int(v) for v in values]))
    return out


def main():
    """Extract the dashboard tables from the wiki log and write them as CSV.

    Positional arguments: ``log`` (the path to Tao's personal log) and ``out`` (the
    output CSV path).

    Raises:
        SystemExit: If a proven total is not 4694 squared, or a conjectured total is not the open count.
    """
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("log", help="path to Terence-Tao's-personal-log.md")
    ap.add_argument("out", help="output CSV")
    args = ap.parse_args()

    text = Path(args.log).read_text()
    heads = list(HEADING.finditer(text))
    rows, bad = [], []
    for k, h in enumerate(heads):
        body = text[h.end(): heads[k + 1].start() if k + 1 < len(heads) else len(text)]
        tables = tables_in(body)
        if not tables:
            continue
        row = {"day": int(h.group(1)), "date": parse_date(h.group(2)).isoformat(), "n_tables": len(tables)}
        for name, (header, values) in zip(NAMES, tables):
            last = "no_conjecture" if "no conjecture" in header[-1] else "open"
            for key, x in zip(["expl_true", "impl_true", "expl_false", "impl_false", last], values):
                row[f"{name}_{key}"] = x
            row[f"{name}_total"] = sum(values)
        checks = {"general_total": TOTAL, "general_conj_total": row["general_open"]}
        if "finite_total" in row:
            checks["finite_total"] = TOTAL
            checks["finite_conj_total"] = row["finite_open"]
        for key, want in checks.items():
            if row.get(key) != want:   # a missing table is reported, not a KeyError
                bad.append((row["date"], key, row.get(key), want))
        rows.append(row)
    fields = sorted({f for r in rows for f in r}, key=lambda f: (f not in ("day", "date", "n_tables"), f))
    with Path(args.out).open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=fields)
        w.writeheader()
        w.writerows(rows)
    print(f"{len(heads)} day headings, {len(rows)} with dashboard tables -> {args.out}", flush=True)
    if bad:
        raise SystemExit(f"dashboard totals inconsistent (date, key, got, want): {bad}")
    print(f"validated: {len(rows)} rows; proven totals = {TOTAL}; conjectured totals = open counts", flush=True)


if __name__ == "__main__":
    main()
