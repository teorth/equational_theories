#!/usr/bin/env python3
"""Step 2: weekly participation on the Zulip `Equational` channel (Zulip only, no identity linking).

Input : a Zulip JSONL dump, one message per line (from fetch_zulip.py)
Output (in --outdir):
  zulip_weekly.csv    one row per week segment (ISO weeks, UTC; weeks split at the main-window edges),
                      zero-activity segments included (0 = observed no activity)
  zulip_summary.json  totals for the main window, after completion, and all time
  private/zulip_people.csv  PER-PERSON table (name, dates, counts) -- private, never publish

People are keyed by Zulip sender_id; bot accounts (common.ZULIP_BOTS) are excluded.
In a segment: poster = >= 1 message; active3 = >= 3 messages; new = first message ever falls in it.
reactors = humans who reacted to a message *sent* in the segment (reactions carry no timestamp);
bot accounts are recognised by the sender_id of their own messages.
"""
import argparse
import bisect
import collections
import csv
import datetime as dt
import json
import os
import statistics

from common import (
    MAIN_END,
    MAIN_START,
    ZULIP_BOTS,
    gini,
    iso_week_label,
    top_share,
    week_segments,
    week_start,
    window_part,
)


def summarize(msgs, first_seg_of):
    """Summarise Zulip activity for one set of messages.

    Args:
        msgs: Messages, each with the ``_week``, ``_date`` and ``_part`` fields that
            ``main`` adds.
        first_seg_of: Map from sender id to the ``(week, part)`` of that sender's
            first message.

    Returns:
        A dict of totals: message and poster counts, new posters, concentration
        shares, the Gini coefficient and median activity spans.
    """
    per_person = collections.Counter(m["sender_id"] for m in msgs)
    weeks_of = collections.defaultdict(set)
    first_d, last_d = {}, {}
    for m in msgs:
        p = m["sender_id"]
        weeks_of[p].add(m["_week"])
        first_d.setdefault(p, m["_date"])
        last_d[p] = m["_date"]
    weeks = sorted({m["_week"] for m in msgs})
    spans = sorted((last_d[p] - first_d[p]).days for p in per_person)
    weeks_active = sorted(len(w) for w in weeks_of.values())
    in_these = {(m["_week"], m["_part"]) for m in msgs}
    median = lambda xs: statistics.median(xs) if xs else 0
    return {
        "messages": len(msgs),
        "distinct_posters": len(per_person),
        "new_posters_in_window": sum(1 for p in per_person if first_seg_of[p] in in_these),
        "calendar_weeks": (weeks[-1] - weeks[0]).days // 7 + 1 if weeks else 0,
        "topics": len({m["subject"] for m in msgs}),
        "posters_with_1_message": sum(1 for n in per_person.values() if n == 1),
        "posters_with_10plus": sum(1 for n in per_person.values() if n >= 10),
        "posters_with_100plus": sum(1 for n in per_person.values() if n >= 100),
        "top1_share": round(top_share(per_person, 1), 4),
        "top5_share": round(top_share(per_person, 5), 4),
        "top10_share": round(top_share(per_person, 10), 4),
        "gini_messages": round(gini(list(per_person.values())), 4),
        "median_weeks_active": median(weeks_active),
        "median_span_days_first_to_last": median(spans),
    }


def main():
    """Compute weekly Zulip participation and write the outputs.

    Writes ``zulip_weekly.csv``, ``zulip_summary.json`` and
    ``private/zulip_people.csv`` to ``--outdir``. Options: ``--messages`` (required)
    and ``--outdir`` (default ``collab_stats``).
    """
    ap = argparse.ArgumentParser()
    ap.add_argument("--messages", required=True)
    ap.add_argument("--outdir", default="collab_stats")
    args = ap.parse_args()
    os.makedirs(os.path.join(args.outdir, "private"), exist_ok=True)

    msgs, n_bot, bot_ids = [], 0, set()
    with open(args.messages) as f:
        for line in f:
            m = json.loads(line)
            if m["sender_email"] in ZULIP_BOTS:
                n_bot += 1
                bot_ids.add(m["sender_id"])
                continue
            d = dt.datetime.fromtimestamp(m["timestamp"], dt.UTC).date()
            m["_date"], m["_week"], m["_part"] = d, week_start(d), window_part(d)
            msgs.append(m)
    msgs.sort(key=lambda m: (m["timestamp"], m["id"]))
    print(f"loaded {len(msgs)} human messages ({n_bot} bot messages excluded)", flush=True)

    names = {m["sender_id"]: m["sender_full_name"] for m in msgs}
    first_seg_of = {}
    for m in msgs:
        first_seg_of.setdefault(m["sender_id"], (m["_week"], m["_part"]))
    by_seg = collections.defaultdict(list)
    for m in msgs:
        by_seg[(m["_week"], m["_part"])].append(m)

    segs = list(week_segments(msgs[0]["_date"], msgs[-1]["_date"]))
    pos = {(wk, part): i for i, (wk, part, _, _) in enumerate(segs)}
    first_pos = sorted(pos[s] for s in first_seg_of.values())
    rows = []
    for wk, part, lo, hi in segs:
        sm = by_seg.get((wk, part), [])
        posters = collections.Counter(m["sender_id"] for m in sm)
        reactors = {r["user_id"] for m in sm for r in m.get("reactions", [])} - bot_ids
        rows.append({
            "iso_week": iso_week_label(wk), "week_start": wk.isoformat(),
            "seg_start": lo.isoformat(), "seg_end": hi.isoformat(), "days": (hi - lo).days + 1,
            "in_main_window": int(part == "main"),
            "messages": len(sm), "posters": len(posters),
            "active3": sum(1 for n in posters.values() if n >= 3),
            "new_posters": sum(1 for p in posters if first_seg_of[p] == (wk, part)),
            "returning_posters": sum(1 for p in posters if first_seg_of[p] != (wk, part)),
            "reactors": len(reactors), "reactors_not_posting": len(reactors - set(posters)),
            "topics_active": len({m["subject"] for m in sm}),
            "top1_share": round(top_share(posters, 1), 4), "top5_share": round(top_share(posters, 5), 4),
            "cumulative_distinct_posters": bisect.bisect_right(first_pos, pos[(wk, part)]),
        })
    with open(os.path.join(args.outdir, "zulip_weekly.csv"), "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)
    print(f"wrote {len(rows)} week segments -> zulip_weekly.csv", flush=True)

    main_msgs = [m for m in msgs if m["_part"] == "main"]
    main_rows = [r for r in rows if r["in_main_window"]]
    peak = lambda key: {k: max(main_rows, key=lambda r: r[key])[k]
                        for k in ("iso_week", "seg_start", "seg_end", "posters", "messages")}
    summary = {
        "source": os.path.basename(args.messages),
        "bot_messages_excluded": n_bot,
        "main_window": [MAIN_START.isoformat(), MAIN_END.isoformat()],
        "week_convention": "ISO weeks (Monday start), UTC dates; weeks split at the main-window edges",
        "main": summarize(main_msgs, first_seg_of),
        "post": summarize([m for m in msgs if m["_part"] == "post"], first_seg_of),
        "all": summarize(msgs, first_seg_of),
        "main_peak_segment_by_posters": peak("posters"),
        "main_peak_segment_by_messages": peak("messages"),
        "main_segments_with_zero_messages": sum(1 for r in main_rows if r["messages"] == 0),
        "posters_first_seen_after_main_window": sum(1 for s in first_seg_of.values() if s[1] == "post"),
    }
    with open(os.path.join(args.outdir, "zulip_summary.json"), "w") as f:
        json.dump(summary, f, indent=2)
        f.write("\n")
    print("wrote zulip_summary.json", flush=True)

    per = {}
    for m in msgs:
        p = per.setdefault(m["sender_id"], {"messages": 0, "main": 0, "weeks": set(),
                                            "first": m["_date"], "last": m["_date"]})
        p["messages"] += 1
        p["main"] += m["_part"] == "main"
        p["weeks"].add(m["_week"])
        p["last"] = m["_date"]
    with open(os.path.join(args.outdir, "private", "zulip_people.csv"), "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["sender_id", "name", "first_date", "last_date", "messages", "main_window_messages", "weeks_active"])
        for sid, p in sorted(per.items(), key=lambda kv: (-kv[1]["messages"], kv[0])):
            w.writerow([sid, names[sid], p["first"], p["last"], p["messages"], p["main"], len(p["weeks"])])
    print(f"wrote private/zulip_people.csv ({len(per)} people; PRIVATE)", flush=True)


if __name__ == "__main__":
    main()
