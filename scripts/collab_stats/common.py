"""Shared definitions for the R1.15 collaboration statistics (see scripts/collab_stats/README.md).

Everything that more than one script must agree on lives here: the analysis window, the
week convention, which accounts are bots, and which recorded events count as "activity".
"""
import datetime as dt

# Analysis window ("main window"): launch of the project to completion of its primary goal.
#   start: first commit and first Zulip message of the project (both 2024-09-26 UTC)
#   end:   all implications formalized (paper intro; Tao's log, Day 201) -- inclusive
MAIN_START = dt.date(2024, 9, 26)
MAIN_END = dt.date(2025, 4, 14)

# Zulip accounts excluded as bots (sender_email).
ZULIP_BOTS = frozenset({
    "notification-bot@zulip.com",
    "mathlib-find-bot@leanprover.zulipchat.com",
    "kim-morrison-claude-code-bot@leanprover.zulipchat.com",
})

# Git author / co-author emails excluded as non-human: GitHub's web-flow address and AI agents
# named in commit metadata (author or Co-authored-by trailer). Names containing "[bot]" are also skipped.
GIT_AI_AGENTS = frozenset({
    "noreply@anthropic.com",            # Claude (all model-name variants)
    "cursoragent@cursor.com",           # Cursor
    "aristotle-harmonic@harmonic.fun",  # Aristotle (Harmonic)
})
GIT_BOTS = GIT_AI_AGENTS | {"noreply@github.com"}

# Kinds of recorded event that count as a person being "active": their own direct actions.
# Recorded but NOT activity: "pr_merged" (credited to the PR author when someone else merges)
# and "task_assigned" (performed by the claim bot).
DIRECT_KINDS = frozenset({"message", "issue_opened", "pr_opened", "issue_comment",
                          "review_comment", "commit", "coauthor"})


def week_start(d):
    """Return the Monday of the ISO week that contains a date.

    Weeks are computed on UTC calendar dates, Monday first.

    Args:
        d: The date to locate.

    Returns:
        The Monday on or before ``d``.
    """
    return d - dt.timedelta(days=d.weekday())


def iso_week_label(d):
    """Format the ISO year and week number of a date.

    Args:
        d: The date to label.

    Returns:
        A string such as ``"2024-W39"``.
    """
    y, w, _ = d.isocalendar()
    return f"{y}-W{w:02d}"


def window_part(d):
    """Classify a date against the main analysis window.

    Args:
        d: The date to classify.

    Returns:
        ``"pre"`` if ``d`` is before ``MAIN_START``, ``"post"`` if it is after
        ``MAIN_END``, and ``"main"`` otherwise.
    """
    return "pre" if d < MAIN_START else "post" if d > MAIN_END else "main"


def week_segments(first, last):
    """Split every ISO week between two dates at the window edges.

    A week that straddles a window edge yields one segment per part, so that no
    ``"main"`` segment contains days outside the window.

    Args:
        first: First date to cover (inclusive).
        last: Last date to cover (inclusive).

    Yields:
        Tuples ``(week_start, part, seg_start, seg_end)``. ``part`` is ``"pre"``,
        ``"main"`` or ``"post"``; the segment bounds are inclusive dates.
    """
    wk = week_start(first)
    while wk <= last:
        wend = wk + dt.timedelta(days=6)
        bounds = {
            "pre": (wk, min(wend, MAIN_START - dt.timedelta(days=1))),
            "main": (max(wk, MAIN_START), min(wend, MAIN_END)),
            "post": (max(wk, MAIN_END + dt.timedelta(days=1)), wend),
        }
        for part in ("pre", "main", "post"):
            lo, hi = bounds[part]
            if lo <= hi:
                yield wk, part, lo, hi
        wk += dt.timedelta(days=7)


def gini(xs):
    """Compute the Gini coefficient of non-negative values.

    Args:
        xs: Non-negative values, such as per-person message counts.

    Returns:
        The Gini coefficient in [0, 1]. Returns 0.0 if ``xs`` is empty or sums to zero.
    """
    xs = sorted(xs)
    n, tot = len(xs), sum(xs)
    if n == 0 or tot == 0:
        return 0.0
    return (2 * sum((i + 1) * x for i, x in enumerate(xs))) / (n * tot) - (n + 1) / n


def top_share(counter, k):
    """Return the share of the total held by the k largest entries.

    Args:
        counter: Mapping from key to count, such as ``collections.Counter``.
        k: Number of largest entries to sum.

    Returns:
        The fraction of the total in the top ``k`` entries. Returns 0.0 if the total is zero.
    """
    tot = sum(counter.values())
    return sum(n for _, n in counter.most_common(k)) / tot if tot else 0.0
