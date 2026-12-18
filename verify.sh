#!/usr/bin/env bash
# Run in a fresh Linux checkout with elan, bubblewrap and Python 3.
set -euo pipefail
cd "$(dirname "$0")"
lean --version
lake build
lake env lean Solution.lean | tee /dev/stderr | grep -F "does not depend on any axioms" >/dev/null
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 - "$(lean --print-prefix)" > "$tmp/check.json" <<'PY'
import json, sys
from pathlib import Path
config = json.loads(Path('comparator.json').read_text())
assert config['theorem_names'] == ['Principia.detach']
assert config['permitted_axioms'] == ['propext', 'Classical.choice', 'Quot.sound']
assert config['challenge_module'] == 'Challenge' and config['solution_module'] == 'Solution'
tools = Path(sys.argv[1]) / 'bin'
config['external_kernels'] = {'nanoda': [str(tools/'nanoda_bin')], 'con-ron': [str(tools/'con-ron')]}
print(json.dumps(config))
PY
lake comparator --config "$tmp/check.json"
# A well-typed proof of a different conclusion must fail comparison.
mkdir "$tmp/control"
cp lean-toolchain lakefile.toml lake-manifest.json Challenge.lean "$tmp/control/"
cd "$tmp/control"
cat > Solution.lean <<'LEAN'
module
public section
theorem Principia.detach (p q : Prop) (_h : (¬ p) ∨ q) (hp : p) : p := hp
LEAN
lake build
if lake comparator --config "$tmp/check.json" > "$tmp/rejection" 2>&1; then
  echo 'Comparator accepted a changed conclusion' >&2
  exit 1
fi
cat "$tmp/rejection"
grep -Ei 'mismatch|does not match|different type|not definitionally equal|not defeq|types differ' "$tmp/rejection"
echo 'Changed conclusion rejected.'
