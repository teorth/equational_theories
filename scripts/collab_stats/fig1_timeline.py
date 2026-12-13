#!/usr/bin/env python3
"""Step 6: Figure 1 -- open implications (top) and people active per week (bottom), shared time axis.

Inputs : <statsdir>/dashboard_series.csv   (step 4: dashboard snapshots, Oct 9 2024 - Apr 14 2025)
         <statsdir>/combined_weekly.csv    (step 3: weekly people counts, strict identity linking)
         inputs/readme_dashboard_oct2024.csv  (README status lines, Oct 4-8 2024; cited per row)
         inputs/milestones.csv                (dated milestones; cited per row)
Output : <statsdir>/fig1_timeline.pdf and .png

Design: two panels with one y-scale each (no dual axis); colours checked for colour-blind
separation; a legend in each panel; zero counts shown as markers (log axis).
Solid lines show arbitrary magmas; dashed lines show finite magmas (available from Nov 19).
The finite series overlap from Dec 13. The 1-day main-window segment on 14 Apr 2025 is omitted from the bars (see caption).
"""
import argparse
import csv
import datetime as dt
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.dates as mdates
import matplotlib.pyplot as plt

TEXT, TEXT2, GRID = "#191919", "#666666", "#e6e6e6"
C_OPEN, C_UNCONJ = "#257de0", "#f47230"     # top panel
C_RET, C_NEW = "#00b894", "#6a4ce2"         # bottom panel
D = dt.date.fromisoformat
INPUTS = Path(__file__).resolve().parent / "inputs"


def read_csv(path):
    """Read a CSV file into a list of row dictionaries.

    Args:
        path: Path to the CSV file.

    Returns:
        One dict per data row, keyed by the header row.
    """
    with Path(path).open(newline="") as f:
        return list(csv.DictReader(f))


def main():
    """Draw Figure 1: open implications (top) and people active per week (bottom).

    Reads the dashboard series and weekly counts from the stats directory, together
    with the transcribed inputs in ``inputs/``, and writes ``fig1_timeline.pdf`` and
    ``fig1_timeline.png`` there. The optional positional argument ``statsdir``
    defaults to ``collab_stats``.
    """
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("statsdir", nargs="?", default="collab_stats")
    args = ap.parse_args()
    stats = Path(args.statsdir)

    readme = read_csv(INPUTS / "readme_dashboard_oct2024.csv")
    milestones = [(D(r["date"]), int(r["marker"])) for r in read_csv(INPUTS / "milestones.csv")]
    series = read_csv(stats / "dashboard_series.csv")
    weekly = [r for r in read_csv(stats / "combined_weekly.csv")
              if r["in_main_window"] == "1" and int(r["days"]) >= 2]

    last_readme = max(D(r["date"]) for r in readme)
    open_pts = sorted([(D(r["date"]), int(r["open"])) for r in readme] +
                      [(D(r["date"]), int(r["general_open"])) for r in series if D(r["date"]) > last_readme])
    # unconjectured count: the README gives it for Oct 8 only (inputs CSV, column unconjectured)
    unconj_pts = sorted([(D(r["date"]), int(r["unconjectured"])) for r in readme if r["unconjectured"]] +
                        [(D(r["date"]), int(r["general_conj_no_conjecture"])) for r in series
                         if D(r["date"]) > last_readme])

    finite_open = sorted((D(r["date"]), int(r["finite_open"])) for r in series if r["finite_open"])
    finite_unconj = sorted((D(r["date"]), int(r["finite_conj_no_conjecture"])) for r in series
                           if r["finite_conj_no_conjecture"])

    plt.rcParams.update({"font.size": 8.5, "axes.edgecolor": TEXT2, "axes.labelcolor": TEXT,
                         "xtick.color": TEXT2, "ytick.color": TEXT2, "font.family": "DejaVu Sans"})
    fig, (a1, a2) = plt.subplots(2, 1, figsize=(7.0, 5.0), sharex=True,
                                 gridspec_kw={"height_ratios": [1.15, 1], "hspace": 0.12})

    # ---- top: open implications, log scale ----
    def plot_line(pts, color, label, *, finite=False, conjectural=False):
        """Plot one open-implications series on the log-scale top panel.

        Zero counts cannot be drawn on a log axis, so they are left out of the line. The
        first zero is marked with a downward triangle at height 1 and labelled "0".

        Args:
            pts: Sorted ``(date, count)`` pairs.
            color: Colour of the line and its markers.
            label: Legend label for the series.
            finite: Use a dashed line and distinct markers for finite magmas.
            conjectural: Use a narrower line and smaller markers when the finite curves coincide.
        """
        pos = [(d, v) for d, v in pts if v > 0]
        style = {"linestyle": "-", "lw": 2, "marker": "o", "markersize": 2.5,
                 "markeredgewidth": 0}
        if finite:
            # The two finite series coincide from 13 December; keep both visible.
            style.update(linestyle="--", lw=1.2 if conjectural else 2.5,
                         marker="o" if conjectural else "s",
                         markersize=2.5 if conjectural else 4,
                         markerfacecolor=color if conjectural else "white",
                         markeredgewidth=0 if conjectural else 0.8)
        a1.plot([d for d, _ in pos], [v for _, v in pos], color=color, zorder=3, label=label, **style)
        zero = next((d for d, v in pts if v == 0), None)
        if zero:  # zero cannot sit on a log axis: marker at 1, labelled "0"
            a1.scatter([zero], [1], marker="v", s=36, color=color, zorder=5)
            a1.annotate("0", xy=(zero, 1), xytext=(0, -10), textcoords="offset points", ha="center",
                        fontsize=7.5, color=TEXT)

    plot_line(open_pts, C_OPEN, "arbitrary: not formalized")
    plot_line(unconj_pts, C_UNCONJ, "arbitrary: not conjecturally resolved")
    plot_line(finite_open, C_OPEN, "finite: not formalized", finite=True)
    plot_line(finite_unconj, C_UNCONJ, "finite: not conjecturally resolved", finite=True, conjectural=True)
    for r in readme:   # approximate points (before the Oct 6 accounting fix) drawn hollow
        if r["approximate"] == "1":
            a1.scatter([D(r["date"])], [int(r["open"])], s=30, facecolors="white", edgecolors=C_OPEN,
                       linewidths=1.5, zorder=5)
    a1.legend(loc="upper right", bbox_to_anchor=(0.93, 0.86), frameon=False, fontsize=8, handlelength=2.8)
    a1.set_yscale("log")
    a1.set_ylim(0.5, 4e6)
    a1.set_ylabel("open implications\n(log scale)")
    a1.set_yticks([1, 10, 100, 1e3, 1e4, 1e5, 1e6])
    a1.set_yticklabels(["1", "10", "100", "1k", "10k", "100k", "1M"])

    # ---- bottom: people active per week, returning + first appearance; bar spans its segment ----
    centre = [D(r["seg_start"]) + dt.timedelta(days=(int(r["days"]) - 1) / 2) for r in weekly]
    width = [int(r["days"]) - 1 for r in weekly]
    new = [int(r["new_any"]) for r in weekly]
    ret = [int(r["active_any"]) - int(r["new_any"]) for r in weekly]
    a2.bar(centre, ret, width=width, color=C_RET, edgecolor="white", linewidth=1, zorder=3, label="returning")
    a2.bar(centre, new, width=width, bottom=ret, color=C_NEW, edgecolor="white", linewidth=1, zorder=3,
           label="first week of activity")
    handles, labels = a2.get_legend_handles_labels()   # stacked order: top segment first
    a2.legend(handles[::-1], labels[::-1], loc="upper right", bbox_to_anchor=(0.93, 1.0), frameon=False, fontsize=8)
    a2.set_ylabel("people active per week\n(Zulip, GitHub, or git)")
    a2.set_ylim(0, 60)

    # ---- shared ----
    for ax in (a1, a2):
        for d, _ in milestones:
            ax.axvline(d, color=TEXT2, lw=0.8, ls=(0, (3, 3)), zorder=1)
        ax.grid(axis="y", color=GRID, lw=0.8, zorder=0)
        for side in ("top", "right"):
            ax.spines[side].set_visible(False)
    for d, k in milestones:
        a1.annotate("①②③④⑤⑥⑦⑧⑨"[k - 1], xy=(d, 4e6), xytext=(3, 0), textcoords="offset points", fontsize=9,
                    color=TEXT2, va="top", ha="left")
    a2.set_xlim(D("2024-09-20"), D("2025-04-24"))
    a2.xaxis.set_major_locator(mdates.MonthLocator())
    a2.xaxis.set_major_formatter(mdates.DateFormatter("%b\n%Y"))
    for lab in a2.get_xticklabels():
        lab.set_fontsize(7.5)

    fig.savefig(stats / "fig1_timeline.pdf", bbox_inches="tight", metadata={"CreationDate": None})
    fig.savefig(stats / "fig1_timeline.png", dpi=200, bbox_inches="tight")
    print(f"wrote {stats}/fig1_timeline.pdf/.png; {len(open_pts)} open points, "
          f"{len(unconj_pts)} unconjectured points, {len(weekly)} week segments", flush=True)


if __name__ == "__main__":
    main()
