#!/usr/bin/env python3
"""Step 0: record exactly which raw inputs a run used: SHA-256 and size of each file, plus pinned commits.

The raw dumps are not committed (too large, and they contain personal data), so this manifest is how a
later run can tell whether it is using the same inputs.
"""
import argparse
import hashlib
import json
from pathlib import Path


def sha256(path):
    """Compute the SHA-256 digest of a file, reading it in 1 MiB chunks.

    Args:
        path: File to hash.

    Returns:
        The hex digest as a string.
    """
    h = hashlib.sha256()
    with Path(path).open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def main():
    """Write a manifest of input file hashes and pinned commits.

    Options: ``--out`` (required), ``--file`` and ``--dir`` (both repeatable), and
    ``--pin`` (``name=commit``, repeatable). A ``--dir`` argument contributes every
    regular file directly inside that directory.
    """
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--out", required=True)
    ap.add_argument("--file", action="append", default=[], help="a raw input file")
    ap.add_argument("--dir", action="append", default=[], help="a directory of raw input files")
    ap.add_argument("--pin", action="append", default=[], help="name=commit")
    args = ap.parse_args()

    files = [Path(f) for f in args.file]
    for d in args.dir:
        files += sorted(p for p in Path(d).iterdir() if p.is_file())
    manifest = {"files": {str(p): {"bytes": p.stat().st_size, "sha256": sha256(p)} for p in files},
                "pinned_commits": dict(pin.split("=", 1) for pin in args.pin)}
    Path(args.out).write_text(json.dumps(manifest, indent=2) + "\n")
    print(f"inputs manifest: {len(files)} files, {len(args.pin)} pinned commits -> {args.out}", flush=True)


if __name__ == "__main__":
    main()
