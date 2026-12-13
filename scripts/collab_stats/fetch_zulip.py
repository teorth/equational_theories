#!/usr/bin/env python3
"""Step 1a: download every message of a Zulip channel as JSONL (needs the `zulip` client and a zuliprc).

The leanprover Zulip is publicly readable, but the API still needs an account's API key:
put it in ~/.zuliprc (Zulip: Settings -> Account & privacy -> API key -> download zuliprc).
Messages are fetched oldest-first, 1000 per request, with markdown left raw (apply_markdown=False),
and written one JSON object per line. The per-person tally printed at the end is a sanity check only.

Usage: python -u scripts/collab_stats/fetch_zulip.py --out equational_messages_YYYY-MM-DD.jsonl
"""
import argparse
import collections
import json
import sys
from pathlib import Path

import zulip


def fetch_all_messages(client, channel, batch_size=1000):
    """Fetch every message of a channel, oldest first.

    Requests batches of up to ``batch_size`` messages and moves the anchor past the
    last message of each batch until the server reports that the newest message has
    been reached.

    Args:
        client: An authenticated ``zulip.Client``.
        channel: Name of the channel (stream) to read.
        batch_size: Number of messages requested per API call.

    Returns:
        All messages in the channel, as the dicts returned by the Zulip API.

    Raises:
        SystemExit: If the API returns an error result.
    """
    messages, anchor = [], "oldest"
    while True:
        result = client.get_messages({"anchor": anchor, "num_before": 0, "num_after": batch_size,
                                      "narrow": [{"operator": "stream", "operand": channel}],
                                      "apply_markdown": False})
        if result["result"] != "success":
            sys.exit(f"error: {result}")
        batch = result["messages"]
        messages.extend(batch)
        print(f"fetched {len(messages)} messages so far...", flush=True)
        if not batch or result.get("found_newest"):
            return messages
        anchor = batch[-1]["id"] + 1


def main():
    """Fetch a Zulip channel and write it as JSON Lines.

    Command-line options: ``--stream`` (default ``Equational``), ``--config``
    (default ``~/.zuliprc``) and ``--out`` (required). Prints the message count and
    the five most frequent senders as a sanity check.
    """
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--stream", default="Equational", help="channel (stream) name")
    ap.add_argument("--config", default=str(Path.home() / ".zuliprc"))
    ap.add_argument("--out", required=True)
    args = ap.parse_args()

    messages = fetch_all_messages(zulip.Client(config_file=args.config), args.stream)
    with Path(args.out).open("w") as f:
        f.writelines(json.dumps(m) + "\n" for m in messages)
    print(f"wrote {len(messages)} messages to {args.out}", flush=True)
    counts = collections.Counter(m["sender_full_name"] for m in messages)
    print(f"{len(counts)} distinct senders; top 5: {counts.most_common(5)}", flush=True)


if __name__ == "__main__":
    main()
