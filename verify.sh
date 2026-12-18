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
for decl in detach instantiate PM_2_05 PM_2_07 PM_2_08 PM_2_04 PM_2_06 E001_printed PM_2_03 PM_2_01 PM_2_02 PM_2_1 PM_2_11 PM_2_12 PM_2_13 PM_2_14 PM_2_16 PM_2_17 PM_2_15; do
  grep -F "'Principia.$decl' does not depend on any axioms" <<< "$audit"
done
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 - "$(lean --print-prefix)" > "$tmp/check.json" <<'PY'
import json, sys
from pathlib import Path
config = json.loads(Path('comparator.json').read_text())
assert config['theorem_names'] == ['Principia.detach', 'Principia.PM_2_05', 'Principia.PM_2_07', 'Principia.PM_2_08', 'Principia.PM_2_04', 'Principia.PM_2_06', 'Principia.E001_printed', 'Principia.PM_2_03', 'Principia.PM_2_01', 'Principia.PM_2_02', 'Principia.PM_2_1', 'Principia.PM_2_11', 'Principia.PM_2_12', 'Principia.PM_2_13', 'Principia.PM_2_14', 'Principia.PM_2_16', 'Principia.PM_2_17', 'Principia.PM_2_15']
assert config['permitted_axioms'] == ['propext', 'Classical.choice', 'Quot.sound']
assert config['challenge_module'] == 'Challenge' and config['solution_module'] == 'Solution'
tools = Path(sys.argv[1]) / 'bin'
config['external_kernels'] = {'nanoda': [str(tools/'nanoda_bin')], 'con-ron': [str(tools/'con-ron')]}
print(json.dumps(config))
PY
lake comparator --config "$tmp/check.json"
# A well-typed proof of a different conclusion must fail comparison.
mkdir "$tmp/control"
cp lean-toolchain lakefile.toml lake-manifest.json Calculus.lean Challenge.lean "$tmp/control/"
cd "$tmp/control"
sed 's/(hp : p) : q :=/(hp : p) : p :=/;s/  Or.elim h .*/  hp/' Challenge.lean > Solution.lean
lake build
if lake comparator --config "$tmp/check.json" > "$tmp/rejection" 2>&1; then
  echo 'Comparator accepted a changed conclusion' >&2
  exit 1
fi
cat "$tmp/rejection"
grep -F "Challenge and solution theorem statement do not match: 'Principia.detach'" "$tmp/rejection"
echo 'Changed conclusion rejected.'
