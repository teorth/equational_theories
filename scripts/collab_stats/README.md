# R1.15: collaboration statistics

Scripts and aggregate results behind the subsection "Participation and progress" in `paper/project.tex`
and the response to referee item R1.15.

## Contents

| File | What it does |
|---|---|
| `fetch_zulip.py` | Downloads every message of the `Equational` Zulip channel as JSONL. Needs a Zulip API key. |
| `fetch_github.py` | Downloads issues, pull requests, comments, review comments, and events of `teorth/equational_theories` (needs `gh auth`). |
| `zulip_participation.py` | Weekly participation on Zulip (Zulip only, no identity linking). |
| `identity_resolution.py` | Links Zulip, GitHub, and git identities into people; writes weekly counts by channel and window totals. |
| `tao_log_dashboard.py` | Extracts the dashboard tables from Terence Tao's personal log on the repository wiki. Checks the general and finite tables sum to 4694², and each conjectured table sums to its open count. |
| `bb5_index_series.py` | Undecided-machine counts of the BB(5) index repository over time (for comparison). |
| `fig1_timeline.py` | Regenerates the participation and progress figure from aggregate data. |
| `paper_numbers.py` | Computes every number quoted in the paper, checks its value against the wording, and checks that the wording is in `paper/project.tex` or `paper/referee reports/response.tex`. |
| `common.py` | Shared definitions: analysis window, week convention, bot accounts, and what counts as activity. |
| `inputs_manifest.py` | Records the SHA-256 and size of each raw input file. |
| `inputs/` | Hand-transcribed inputs (README dashboard lines, milestone dates). Each row cites its source. |
| `results/` | Six retained aggregate/provenance files supporting the manuscript. No per-person data. |

## Running

Python 3.11. From the repository root:

```bash
pip install -r requirements.txt -r scripts/collab_stats/requirements-collab.txt
```

Most analysis scripts default to `collab_stats/` for their outputs. Use `--outdir` to select a
working directory, and `--statsdir` (or the positional directory argument to `fig1_timeline.py`)
to read those results. Keep raw inputs and private working files outside the repository.

### Regenerating the figure

No credentials or private data are required. From the repository root:

```bash
work=$(mktemp -d)
cp scripts/collab_stats/results/{combined_weekly,dashboard_series}.csv "$work/"
python3 scripts/collab_stats/fig1_timeline.py "$work"
```

The regenerated figure is `$work/fig1_timeline.png` (also available as PDF). The only
version-controlled image from this analysis is `paper/proj_mgmt_figures/collab_timeline.png`.
To update it intentionally, copy the regenerated PNG to that location.

### Credentials

The two fetch scripts need credentials, as does optional GitHub profile fetching by `identity_resolution.py`.

| Used by | Credential | How to get it |
|---|---|---|
| `fetch_zulip.py` | Zulip API key, read from `~/.zuliprc` (override with `--config`) | In the Zulip web app: Personal settings → Account & privacy → "Show/change your API key", then "Download zuliprc" and save it as `~/.zuliprc`. The key is personal; do not commit it. |
| `fetch_github.py`, and `identity_resolution.py` with `--fetch-profiles` | GitHub login for the `gh` CLI | Install `gh`, then run `gh auth login` (HTTPS, browser or token). Reading a public repository needs no extra scopes. The `gh` token is kept by `gh` itself, not in the repository. |

Check `gh` with `gh auth status` before a fetch. Zulip dumps and GitHub dumps are personal data: keep them outside the
repository (the scripts' `--out` option takes any path).

**What is not in the repository.** The raw Zulip and GitHub dumps are not committed. `identity_resolution.py`
also reads hand-reviewed identity links, which are not published. Without the original reviewed links, exact reproduction of the published
identity-level counts is not guaranteed; independent reconstruction is described below. `results/` retains the published aggregate counts
and the input manifest, which identifies the raw inputs and pinned repository revisions.

Pinned commits for the external inputs are in `results/inputs_manifest.json`: `etp_repo` is the
`--ref` used below, `wiki` is the commit for `tao_log_dashboard.py`, and `bb5_index` is the commit
for `bb5_index_series.py`. Its file hashes describe the original dumps, so a fresh fetch will not
match them.

### Generating and reviewing the identity mapping

From the repository root, set `WORK` to a private working directory outside the repository.
Set `ZULIP` and `GITHUB` to the raw dump file and directory, respectively. To obtain fresh
dumps (which may differ from the original snapshots):

```bash
WORK=$(mktemp -d)
mkdir -p "$WORK/private"
ZULIP="$WORK/zulip.jsonl"
GITHUB="$WORK/github"
python3 scripts/collab_stats/fetch_zulip.py --out "$ZULIP"
python3 scripts/collab_stats/fetch_github.py --out "$GITHUB"
```

The initial run can use a nonexistent overrides file, or a CSV containing only the header
`a,b,decision,confidence`. Do not overwrite existing reviewed overrides.

```bash
python3 scripts/collab_stats/identity_resolution.py \
    --zulip "$ZULIP" --github "$GITHUB" --repo . \
    --ref 5701d2b31c520afb7a94e6baabaa8b892ec24c01 \
    --overrides "$WORK/private/identity_overrides.csv" \
    --outdir "$WORK" --fetch-profiles
```

The script writes `private/identity_map.csv`, `private/identity_candidates.csv`, and
`private/events.csv`, along with aggregate results. Automatic linking uses visible Zulip email
addresses, GitHub noreply addresses, squash-merge metadata, exact normalized names, and
git emails that share one normalized author name (two or more words), as described in the
script's docstring. Review the candidate links and resulting identity
groups for omissions or incorrect matches. Record verified manual merges and nonhuman
exclusions in the overrides CSV. For example (fictitious identities):

```csv
a,b,decision,confidence
zulip_name:Example Person,gh:example-login,merge,certain
git_name:Example Automation,,nonhuman,certain
```

Supported key prefixes are `zulip_name:`, `gh:`, and `git_name:`; names must match the
original recorded names exactly. Use `certain` for verified matches, and `probable` or
`uncertain` for weaker evidence. Uncertain candidates are not automatically merged.
Rerun the same command with the reviewed overrides; the default threshold is `certain`.
The GitHub profile cache can be reused on subsequent runs. For sensitivity analysis,
use a separate working directory with `--min-confidence probable --tag _probable`
(the private tables are not tag-suffixed).

Overrides support additional merges and nonhuman exclusions, not splitting automatic
links. Review any erroneous automatic matches in the matching code itself. Keep all
per-person files private. The reviewed overrides file is the record of the review, so keep it
with the other private files, outside the repository and never committed. Record SHA-256
hashes (not contents) of the private outputs with `sha256sum`, so that a rerun can be checked
for an exact match against the recorded hashes. Exact reproduction of the original counts requires the original
dumps, profile cache, and reviewed overrides; independent reconstructions may differ.

### Reconstructing the other aggregate results

Using the same `WORK` and `ZULIP` variables as above (set them in the same shell session; they
do not carry over to a new one), generate the Zulip-only statistics:

```bash
python3 scripts/collab_stats/zulip_participation.py \
    --messages "$ZULIP" --outdir "$WORK"
```

Extract the dashboard counts from the pinned revision of the project wiki:

```bash
git clone https://github.com/teorth/equational_theories.wiki.git "$WORK/wiki"
git -C "$WORK/wiki" checkout --detach e4098bf657b42f96ca766fdbb14e58ef0adb15e8
python3 scripts/collab_stats/tao_log_dashboard.py \
    "$WORK/wiki/Terence-Tao's-personal-log.md" "$WORK/dashboard_series.csv"
```

Reconstruct the Busy Beaver comparison from the pinned index history (a full clone,
not a shallow clone, is needed):

```bash
git clone https://github.com/bbchallenge/bbchallenge-undecided-index.git "$WORK/bb5-index"
git -C "$WORK/bb5-index" checkout --detach 8987ec57d91477f56d21b0f6bbc2885d6ad9b0d3
python3 scripts/collab_stats/bb5_index_series.py \
    "$WORK/bb5-index" "$WORK/bb5_undecided_series.csv"
```

Confirm that both clones are at their pinned commits. Each command should print the short hash
shown in the comment:

```bash
git -C "$WORK/wiki" rev-parse --short HEAD        # e4098bf
git -C "$WORK/bb5-index" rev-parse --short HEAD   # 8987ec5
```

Together with the identity-resolution outputs, these files supply the inputs for
`paper_numbers.py`. To generate the figure from the reconstructed data, run
`python3 scripts/collab_stats/fig1_timeline.py "$WORK"`.

### Retained data and generated diagnostics

- `combined_weekly.csv` and `dashboard_series.csv`: data for the figure and manuscript checks.
- `combined_summary.json` and `zulip_summary.json`: participation and concentration statistics.
- `bb5_undecided_series.csv`: historical counts for the Busy Beaver comparison.
- `inputs_manifest.json`: raw-input hashes and pinned revisions.

The alternative identity-matching outputs (`combined_weekly_probable.csv` and
`combined_summary_probable.json`), Zulip-only weekly counts (`zulip_weekly.csv`), the duplicate
figure, and the numerical validation report (`paper_numbers.json`) are generated diagnostics;
regenerate them as needed rather than commit them.

### Checking the paper text (maintainers)

Run the following from the repository root, with `WORK` pointing to a private working directory
containing the published aggregate results plus `private/identity_map.csv` and
`private/events.csv` from the identity-resolution step. Set `ZULIP` and `GITHUB` to the paths of
the raw Zulip JSONL and GitHub dump directory, respectively.

```bash
python3 scripts/collab_stats/paper_numbers.py --statsdir "$WORK" \
    --zulip "$ZULIP" --github "$GITHUB" --paper .
```

This writes `paper_numbers.json` in the working directory; the report is not committed.

## Definitions (as stated in the paper)

- **Main window:** 2024-09-26 (first commit and first message) to 2025-04-14 (all implications formalized), inclusive.
- **Weeks:** ISO weeks (Monday start) on UTC dates. A week that straddles a window edge is split into segments.
- **Active in a week:** posted on Zulip, opened or commented on an issue or pull request, wrote a review comment,
  or wrote or co-wrote a commit (`common.DIRECT_KINDS`). Merges done by others and claim-bot assignments are
  recorded but are not activity. Commits are dated by author date.
- **Bots** are excluded: the Zulip accounts in `common.ZULIP_BOTS`, GitHub accounts of type Bot or ending in
  `[bot]`, and the git emails in `common.GIT_BOTS` (GitHub web-flow and AI agents named in commit
  metadata: Claude, Cursor, Aristotle).
- **People** are linked across Zulip, GitHub, and git automatically only on strong evidence (see the docstring of
  `identity_resolution.py`), plus hand-reviewed links. The strict run uses only links marked certain; the
  optional `_probable` outputs also use probable ones, to show the range. The counts are approximate in both directions.
- **Results curve:** "open" is the dashboard's *No proof* column (not formalized in Lean); "not even
  conjecturally resolved" is its *No conjecture* column. The Oct 4–5 counts predate the dashboard's Oct 6
  accounting fix and are approximate.

## Privacy

Running the identity and participation scripts writes per-person files (names, identity links, and the event
table) to a `private/` directory under the output directory. These are not committed. The default working directory and private subdirectories under
`scripts/collab_stats/` are ignored by git. Everything retained in `results/` is aggregate
or provenance data suitable for publication. Do not force-add private files.
