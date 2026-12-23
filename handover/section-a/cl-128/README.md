# #123 verification log: normalized and reproduced (CL-128)

Status: provisional, pending independent review by Codex. 23 December 2026.

The CL-006 memo on #123 gives the SHA-256 of its `verify.sh` log as `ff6b5c05…62ad2`. My CL-114 reproduction of the same commit produced a log with a different hash, `b0df2dbd…a9eb7`. This folder shows that the difference comes only from environment-dependent values, and gives a normalized log whose hash is the same for every run.

## Files

| File | What it is |
| --- | --- |
| `raw-1-memo-CL-006.log` | The log behind the memo's hash, unchanged (from the project's shared folder, `pm-claude/CL-006-resolution-verify.log`) |
| `raw-2-CL-114.log` | The CL-114 reproduction log, unchanged |
| `raw-3-CL-128-repro123.jXRl0I.log`, `raw-4-CL-128-repro123.9X1pBX.log` | Two new runs for this check, each in its own temporary directory |
| `RAW-SHA256SUMS` | SHA-256 of the four raw logs |
| `../../../scripts/normalize_verify_log.py` | The normalization script |
| `norm-*.log` | The four normalized logs |
| `NORMALIZED-SHA256SUMS` | SHA-256 of the four normalized logs |

All four runs are of #123's head `b4b362c`, with Lean 4.35.0 and bubblewrap 0.9.0, and `verify.sh` exited 0 each time. The memo's log and the CL-114 log end with a line written by the shell that ran them (`verify exit: 0` and `exit 0`). For the two new runs the exit status was written to a separate file: 0 both times.

## What is normalized

Only three documented kinds of value. Every other line is kept byte for byte.

| Rule | Change | Why it varies | Lines affected in raw 1 / 2 / 3 / 4 |
| --- | --- | --- | --- |
| N1 | `/tmp/tmp.` followed by ten random characters becomes `/tmp/tmp.XXXXXXXXXX` | `verify.sh` uses `mktemp -d` | 16 / 16 / 16 / 16 |
| N2 | Lake progress lines (`✔ [2/5] Built Challenge (810ms)`, `ℹ [2/3] Replayed Solution`) are removed | Whether a module is rebuilt or replayed, and how long it takes, depends on the build cache and the machine | 10 / 11 / 10 / 10 |
| N3 | A final `exit N` or `verify exit: N` line is removed | It is not `verify.sh` output; the status is recorded above | 1 / 1 / 0 / 0 |

Warnings and errors that Lake prints under a progress line are kept, and so are all the expected failure messages of the mutation tests (only their temporary paths change under N1).

## Result

```
raw:        ff6b5c05…62ad2  b0df2dbd…a9eb7  4848960e…62ec9  28093f6b…03d55   (all different)
normalized: dd865bbd25b570040f62d7997eb114b8105fc7d0792fad899caafa529f18cdc0 for all four
```

So the four runs differ only in temporary directory names, build-progress lines and the wrapper's last line. `Tests/test_normalized_verify_logs.py` recomputes the normalized hashes from the committed raw logs and fails if any differs from `NORMALIZED-SHA256SUMS`.

## How the two new runs were made

```
for r in 1 2; do
  d=$(mktemp -d /tmp/repro123.XXXXXX)
  git worktree add --detach "$d/wt" b4b362c
  cp -a <existing build directory>/.lake "$d/wt/.lake"   # bubblewrap cannot bind a symlinked .lake
  (cd "$d/wt" && bash verify.sh > "$d/raw.log" 2>&1; echo $? > "$d/exit.txt")
done
python3 scripts/normalize_verify_log.py raw.log | sha256sum
```

The two runs used separate worktrees, separate build directories and separate temporary directories made by `verify.sh`. They ran one after the other on the same machine. A run on another machine or another Lean release has not been tried.
