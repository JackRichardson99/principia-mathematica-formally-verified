#!/usr/bin/env bash
# Run in a fresh Linux checkout with elan, bubblewrap and Python 3.
set -euo pipefail
cd "$(dirname "$0")"
lean --version
# Section A baseline at 18a14c9. The prefix comparison alone accepts
# coordinated edits to all three copies. A change here needs explicit
# review of the Calculus.lean diff, including presentation-only changes.
check_basis() {
  printf '%s  %s\n' '05d1e27e6b61e53e4e160757b22e94cbb2e0e44b384a513781aef8fe8a5dad55' "$1" |
    sha256sum --check --status -
}
if ! check_basis Calculus.lean; then
  echo 'Section A basis differs from 18a14c9. Review the Calculus.lean diff before changing the baseline.' >&2
  exit 1
fi
# The hosted file slots require standalone modules. Reject any drift.
for file in Challenge.lean Solution.lean; do
  head -n "$(wc -l < Calculus.lean)" "$file" | cmp Calculus.lean -
done
lake build
audit=$(lake env lean Solution.lean)
echo "$audit"
# comparator.json is the single list of theorem targets. Every target, and the
# substitution metatheorem, must report no axioms.
mapfile -t targets < <(python3 -c 'import json; print("\n".join(json.load(open("comparator.json"))["theorem_names"]))')
if [ "${#targets[@]}" -eq 0 ]; then
  echo 'comparator.json lists no theorem targets' >&2
  exit 1
fi
for decl in "${targets[@]}" Principia.instantiate; do
  grep -F "'$decl' does not depend on any axioms" <<< "$audit"
done
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 - "$(lean --print-prefix)" > "$tmp/check.json" <<'PY'
import json, sys
from pathlib import Path
config = json.loads(Path('comparator.json').read_text())
# The axiom whitelist and module names are part of the trust boundary: never widen them silently.
assert config['permitted_axioms'] == ['propext', 'Classical.choice', 'Quot.sound']
assert config['challenge_module'] == 'Challenge' and config['solution_module'] == 'Solution'
expected_defs = {'Principia.PM_' + suffix for suffix in
                 ('2_33', '3_01', '3_02', '4_01', '4_02', '4_34')}
if set(config['definition_names']) != expected_defs:
    sys.exit('Reconcile definition targets with the Lean equations in verify.sh')
names = config['theorem_names'] + config['definition_names']
assert len(names) == len(set(names)), 'duplicate comparator target'
assert all(n.startswith('Principia.') for n in names)
tools = Path(sys.argv[1]) / 'bin'
config['external_kernels'] = {'nanoda': [str(tools/'nanoda_bin')], 'con-ron': [str(tools/'con-ron')]}
print(json.dumps(config))
PY
lake comparator --config "$tmp/check.json"

# A well-typed proof of a different conclusion must fail comparison.
# Control 1 changes the modern detachment control. Control 2 restates the last
# theorem of Challenge.lean as p ⊃ p, proved by ∗2·08. Nothing depends on the last
# theorem, so nothing else needs to change as chapters are added.
reject() {
  local name=$1 decl=$2 script=$3
  mkdir "$tmp/$name"
  cp lean-toolchain lakefile.toml lake-manifest.json Calculus.lean Challenge.lean "$tmp/$name/"
  (
    cd "$tmp/$name"
    sed "$script" Challenge.lean > Solution.lean
    if cmp -s Challenge.lean Solution.lean; then
      echo "Control $name did not change Solution.lean" >&2
      exit 1
    fi
    lake build
    if lake comparator --config "$tmp/check.json" > "$tmp/$name.log" 2>&1; then
      echo "Comparator accepted a changed conclusion ($name)" >&2
      exit 1
    fi
    cat "$tmp/$name.log"
    grep -F "Challenge and solution theorem statement do not match: '$decl'" "$tmp/$name.log"
  )
  echo "Changed conclusion of $decl rejected."
}
reject detach Principia.detach \
  's/(hp : p) : q :=/(hp : p) : p :=/;s/  Or.elim h .*/  hp/'
last=$(grep -E '^theorem Principia\.[A-Za-z0-9_]+ \([a-z ]+: Formula\) :$' Challenge.lean | tail -1 | cut -d' ' -f2)
if [ -z "$last" ] || [ "$(grep -E '^theorem ' Challenge.lean | tail -1 | cut -d' ' -f2)" != "$last" ]; then
  echo "The last theorem of Challenge.lean does not have the expected header" >&2
  exit 1
fi
reject last "$last" \
  "/^theorem ${last//./\\.} (/{p;s/.*/    Derives (imp p p) :=\\n  PM_2_08 p/;q}"

# The comparator accepted a reassociated ∗2·33 in run 50712590457.
# Check each module separately against the same explicit syntax equations.
check_definitions() {
  local module=$1
  {
    echo "import $module"
    cat <<'LEAN'
open Principia Principia.Formula
variable (p q r : Formula)
example : PM_2_33 p q r = disj (disj p q) r := by rfl
example : PM_3_01 p q = neg (disj (neg p) (neg q)) := by rfl
example : PM_3_02 p q r = PM_3_01 (imp p q) (imp q r) := by rfl
example : PM_4_01 p q = PM_3_01 (imp p q) (imp q p) := by rfl
example : PM_4_02 p q r = PM_3_01 (PM_4_01 p q) (PM_4_01 q r) := by rfl
example : PM_4_34 p q r = PM_3_01 (PM_3_01 p q) r := by rfl
LEAN
  } > "$tmp/DefinitionCheck.lean"
  lake env lean "$tmp/DefinitionCheck.lean"
}
check_definitions Challenge
check_definitions Solution
echo 'Six definition equations checked in each module.'

# ∗2·33, Vol. I p. 110. Same type, different syntax tree. The positive
# comparison above uses the original Solution. Change only its unused body.
(
  mkdir "$tmp/grouping33"
  cp lean-toolchain lakefile.toml lake-manifest.json Calculus.lean Challenge.lean Solution.lean "$tmp/grouping33/"
  cd "$tmp/grouping33"
  python3 - "$tmp/check.json" <<'PY'
from pathlib import Path
import json, sys
name = 'Principia.PM_2_33'
if name not in json.loads(Path(sys.argv[1]).read_text())['definition_names']:
    sys.exit('Missing definition target ' + name)
src = Path('Solution.lean')
text = src.read_text()
header = 'def ' + name + ' (p q r : Formula) := '
old = header + 'disj (disj p q) r'
new = header + 'disj p (disj q r)'
if text.splitlines().count(old) != 1 or text.count(old) != 1:
    sys.exit('Expected exactly one left-grouped ∗2·33 definition')
src.write_text(text.replace(old, new))
PY
  lake build
  echo 'Right-grouped ∗2·33 built successfully.'
  if check_definitions Solution > "$tmp/grouping33.log" 2>&1; then
    echo 'Definition check accepted right-grouped ∗2·33' >&2
    exit 1
  fi
  cat "$tmp/grouping33.log"
  grep -F 'PM_2_33' "$tmp/grouping33.log"
  grep -F 'rfl' "$tmp/grouping33.log"
  echo 'Definition check rejected the changed body of Principia.PM_2_33.'
)
