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
for decl in detach instantiate PM_2_05 PM_2_07 PM_2_08 PM_2_04 PM_2_06 E001_printed PM_2_03 PM_2_01 PM_2_02 PM_2_1 PM_2_11 PM_2_12 PM_2_13 PM_2_14 PM_2_16 PM_2_17 PM_2_15 \
  PM_2_18 PM_2_2 PM_2_21 PM_2_24 PM_2_25 PM_2_26 PM_2_27 PM_2_3 PM_2_31 PM_2_32 PM_2_36 PM_2_37 PM_2_38 PM_2_4 PM_2_41 PM_2_42 PM_2_43 PM_2_45 PM_2_46 PM_2_47 PM_2_48 PM_2_49 PM_2_5 PM_2_51 PM_2_52 PM_2_521 PM_2_53 PM_2_54 PM_2_55 PM_2_56 PM_2_6 PM_2_61 PM_2_62 PM_2_621 PM_2_63 PM_2_64 PM_2_65 PM_2_67 PM_2_68 PM_2_69 PM_2_73 PM_2_74 PM_2_75 PM_2_76 PM_2_77 PM_2_8 PM_2_81 PM_2_82 PM_2_83 PM_2_85 PM_2_86 PM_3_01 PM_3_02 PM_3_03; do
  grep -F "'Principia.$decl' does not depend on any axioms" <<< "$audit"
done
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 - "$(lean --print-prefix)" > "$tmp/check.json" <<'PY'
import json, sys
from pathlib import Path
config = json.loads(Path('comparator.json').read_text())
assert config['theorem_names'] == ['Principia.detach', 'Principia.PM_2_05', 'Principia.PM_2_07', 'Principia.PM_2_08', 'Principia.PM_2_04', 'Principia.PM_2_06', 'Principia.E001_printed', 'Principia.PM_2_03', 'Principia.PM_2_01', 'Principia.PM_2_02', 'Principia.PM_2_1', 'Principia.PM_2_11', 'Principia.PM_2_12', 'Principia.PM_2_13', 'Principia.PM_2_14', 'Principia.PM_2_16', 'Principia.PM_2_17', 'Principia.PM_2_15',
    'Principia.PM_2_18', 'Principia.PM_2_2', 'Principia.PM_2_21', 'Principia.PM_2_24', 'Principia.PM_2_25', 'Principia.PM_2_26', 'Principia.PM_2_27', 'Principia.PM_2_3', 'Principia.PM_2_31', 'Principia.PM_2_32', 'Principia.PM_2_36', 'Principia.PM_2_37', 'Principia.PM_2_38', 'Principia.PM_2_4', 'Principia.PM_2_41', 'Principia.PM_2_42', 'Principia.PM_2_43', 'Principia.PM_2_45', 'Principia.PM_2_46', 'Principia.PM_2_47', 'Principia.PM_2_48', 'Principia.PM_2_49', 'Principia.PM_2_5', 'Principia.PM_2_51', 'Principia.PM_2_52', 'Principia.PM_2_521', 'Principia.PM_2_53', 'Principia.PM_2_54', 'Principia.PM_2_55', 'Principia.PM_2_56', 'Principia.PM_2_6', 'Principia.PM_2_61', 'Principia.PM_2_62', 'Principia.PM_2_621', 'Principia.PM_2_63', 'Principia.PM_2_64', 'Principia.PM_2_65', 'Principia.PM_2_67', 'Principia.PM_2_68', 'Principia.PM_2_69', 'Principia.PM_2_73', 'Principia.PM_2_74', 'Principia.PM_2_75', 'Principia.PM_2_76', 'Principia.PM_2_77', 'Principia.PM_2_8', 'Principia.PM_2_81', 'Principia.PM_2_82', 'Principia.PM_2_83', 'Principia.PM_2_85', 'Principia.PM_2_86', 'Principia.PM_3_03']
assert config['definition_names'] == ['Principia.PM_2_33', 'Principia.PM_3_01', 'Principia.PM_3_02']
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
