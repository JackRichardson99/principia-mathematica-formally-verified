#!/usr/bin/env bash
# Section A controls carried over from verification/section-a-controls (review item M3).
# 1. Substitution and grouping controls, checked against Challenge and Solution and
#    required to report no axioms.
# 2. Fixed statements of the six metatheory declarations in Solution, then a changed
#    statement in a fresh copy that builds and must fail with one named error.
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

check() {  # check <dir> <module> <test file> <log>
  local file
  file=$(mktemp "$tmp/Check_$2.XXXXXX.lean")
  { echo 'import Lean'; echo "import $2"; cat "$3"; } > "$file"
  (cd "$1" && lake env lean "$file") > "$4" 2>&1
}

lake build Challenge Solution
controls=Tests/Lean/SubstitutionControls.lean
mapfile -t decls < <(sed -n 's/^#print axioms //p' "$controls")
test "${#decls[@]}" -eq 6
for module in Challenge Solution; do
  if ! check . "$module" "$controls" "$tmp/controls-$module.log"; then
    cat "$tmp/controls-$module.log"
    echo "Substitution controls failed in $module" >&2
    exit 1
  fi
  for decl in "${decls[@]}"; do
    grep -Fx "'$decl' does not depend on any axioms" "$tmp/controls-$module.log"
  done
  echo "Six substitution and grouping controls hold in $module without axioms."
done

forms=Tests/Lean/MetatheoryForms.lean
if ! check . Solution "$forms" "$tmp/forms.log"; then
  cat "$tmp/forms.log"
  echo 'Metatheory statements changed in Solution' >&2
  exit 1
fi
echo 'Six metatheory statements match in Solution.'

# Negative twin: weaken the conclusion of identityInterpretation. The copy builds
# because nothing downstream uses it; the statement check must name it.
dir="$tmp/weakened"
mkdir "$dir"
cp lean-toolchain lakefile.toml lake-manifest.json Calculus.lean Challenge.lean Solution.lean "$dir/"
python3 - "$dir/Solution.lean" <<'PY'
import sys
from pathlib import Path
path = Path(sys.argv[1])
text = path.read_text()
old = ('theorem Principia.identityInterpretation (v : Nat → Prop) (p : Formula) :\n'
       '    holds v p → holds v p :=\n'
       '  (bridge v p p).mp (sound v (PM_2_08 p))')
new = ('theorem Principia.identityInterpretation (v : Nat → Prop) (p : Formula) :\n'
       '    holds v p → True :=\n'
       '  fun _ => trivial')
if text.count(old) != 1:
    sys.exit('Expected exactly one identityInterpretation')
path.write_text(text.replace(old, new))
PY
(cd "$dir" && lake build Solution)
if check "$dir" Solution "$forms" "$dir/forms.log"; then
  echo 'Statement check accepted a weakened identityInterpretation' >&2
  exit 1
fi
cat "$dir/forms.log"
test "$(grep -c 'error:' "$dir/forms.log")" -eq 1
grep -F 'form: statement of Principia.identityInterpretation differs' "$dir/forms.log"
echo 'Rejected weakened Principia.identityInterpretation.'
