#!/usr/bin/env bash
# Check that ∗3·1 and ∗3·11 keep the abbreviation ∗3·01 on the printed side, in
# Challenge and Solution separately. Then restate each theorem with p.q unfolded in
# a fresh copy, which still builds, and require exactly one named failure.
set -euo pipefail
cd "$(dirname "$0")/.."
forms=Tests/Lean/StatementForms.lean
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

run_forms() {  # run_forms <dir> <module> <log>; the check file stays outside the checkout
  local file
  file=$(mktemp "$tmp/FormCheck_$2.XXXXXX.lean")
  { echo 'import Lean'; echo "import $2"; cat "$forms"; } > "$file"
  (cd "$1" && lake env lean "$file") > "$3" 2>&1
}

lake build Challenge Solution
for module in Challenge Solution; do
  if ! run_forms . "$module" "$tmp/$module.log"; then
    cat "$tmp/$module.log"
    echo "Statement forms changed in $module" >&2
    exit 1
  fi
  echo "∗3·1 and ∗3·11 keep their unexpanded forms in $module."
done

# unfold <name> <module> <theorem> <old statement line> <new statement line>
unfold() {
  local name=$1 module=$2 decl=$3 old=$4 new=$5
  local dir="$tmp/$name"
  mkdir "$dir"
  cp lean-toolchain lakefile.toml lake-manifest.json Calculus.lean Challenge.lean Solution.lean "$dir/"
  python3 - "$dir/$module.lean" "$decl" "$old" "$new" <<'PY'
import sys
from pathlib import Path
path, decl, old, new = Path(sys.argv[1]), sys.argv[2], sys.argv[3], sys.argv[4]
text = path.read_text()
header = f'theorem {decl} (p q : Formula) :\n'
block = header + old
if text.count(block) != 1:
    sys.exit(f'Expected exactly one statement of {decl}')
path.write_text(text.replace(block, header + new))
PY
  (cd "$dir" && lake build "$module")
  if run_forms "$dir" "$module" "$dir/forms.log"; then
    echo "Statement check accepted unfolded $decl in $module" >&2
    exit 1
  fi
  cat "$dir/forms.log"
  test "$(grep -c 'error:' "$dir/forms.log")" -eq 1
  grep -F "form: statement of $decl differs" "$dir/forms.log"
  echo "Rejected unfolded $decl in $module."
}

expansion='neg (disj (neg p) (neg q))'
unfold solution-3-1 Solution Principia.PM_3_1 \
  "    Derives (imp (PM_3_01 p q) ($expansion)) :=" \
  "    Derives (imp ($expansion) ($expansion)) :="
unfold solution-3-11 Solution Principia.PM_3_11 \
  "    Derives (imp ($expansion) (PM_3_01 p q)) :=" \
  "    Derives (imp ($expansion) ($expansion)) :="
unfold challenge-3-11 Challenge Principia.PM_3_11 \
  "    Derives (imp ($expansion) (PM_3_01 p q)) :=" \
  "    Derives (imp ($expansion) ($expansion)) :="
echo 'Unexpanded forms checked in two modules; three unfolded statements rejected.'
