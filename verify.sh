#!/usr/bin/env bash
# Run in a fresh Linux checkout with elan, bubblewrap and Python 3.
set -euo pipefail
cd "$(dirname "$0")"
lean --version
# The hosted file slots require standalone modules. Reject any drift.
for file in Challenge.lean Solution.lean; do
  head -n "$(wc -l < Calculus.lean)" "$file" | cmp Calculus.lean -
done
lake build
audit=$(lake env lean Solution.lean)
echo "$audit"
# The ledger tracks historical targets. Add modern controls only at verification time.
strict=(Principia.instantiate Principia.grouping33 Principia.substIdentity Principia.substComposition Principia.substSwap Principia.groupingDistinct)
semantic=(Principia.bridge Principia.sound Principia.identityInterpretation Principia.consistent Principia.not_derives_var)
mapfile -t targets < <(python3 -c 'import json; print("\n".join(json.load(open("comparator.json"))["theorem_names"]))')
if [ "${#targets[@]}" -eq 0 ]; then
  echo 'comparator.json lists no theorem targets' >&2
  exit 1
fi
for decl in "${targets[@]}" "${strict[@]}"; do
  grep -Fx "'$decl' does not depend on any axioms" <<< "$audit"
done
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 - "$(lean --print-prefix)" "${strict[@]}" "${semantic[@]}" > "$tmp/check.json" <<'PY'
import json, sys
from pathlib import Path
config = json.loads(Path('comparator.json').read_text())
# The axiom whitelist and module names are part of the trust boundary: never widen them silently.
assert config['permitted_axioms'] == ['propext', 'Classical.choice', 'Quot.sound']
assert config['challenge_module'] == 'Challenge' and config['solution_module'] == 'Solution'
# The classical whitelist is an upper bound. The exact per-declaration
# audit above enforces zero axioms outside the five semantic controls.
config['theorem_names'].extend(sys.argv[2:])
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
