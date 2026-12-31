#!/usr/bin/env bash
# Check the three copies of the Section A calculus against Tests/Lean/CalculusSpec.lean,
# then show that six coordinated changes to the calculus each elaborate and are each
# rejected by exactly one named specification check. Run from a built checkout.
set -euo pipefail
cd "$(dirname "$0")/.."
spec=Tests/Lean/CalculusSpec.lean
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

run_spec() {  # run_spec <dir> <module> <output file>; the check file stays outside the checkout
  local file
  file=$(mktemp "$tmp/SpecCheck_$2.XXXXXX.lean")
  { echo 'import Lean'; echo "import $2"; cat "$spec"; } > "$file"
  (cd "$1" && lake env lean "$file") > "$3" 2>&1
}

# Positive: the unchanged modules satisfy the specification.
lake build Calculus Challenge Solution
for module in Calculus Challenge Solution; do
  if ! run_spec . "$module" "$tmp/$module.log"; then
    cat "$tmp/$module.log"
    echo "Specification check failed for $module" >&2
    exit 1
  fi
  echo "Calculus specification holds in $module."
done

# Negative: change Calculus.lean in a fresh copy. The changed module must build,
# and the specification must then fail with one error carrying the expected text.
mutate() {  # mutate <name> <expected error text> <python replacement pairs...>
  local name=$1 expected=$2
  shift 2
  local dir="$tmp/$name"
  mkdir "$dir"
  cp lean-toolchain lakefile.toml lake-manifest.json Calculus.lean "$dir/"
  python3 - "$dir/Calculus.lean" "$@" <<'PY'
import sys
from pathlib import Path
path = Path(sys.argv[1])
text = path.read_text()
pairs = sys.argv[2:]
for old, new in zip(pairs[::2], pairs[1::2]):
    if text.count(old) != 1:
        sys.exit(f'Expected exactly one occurrence of {old!r}')
    text = text.replace(old, new)
path.write_text(text)
PY
  if cmp -s Calculus.lean "$dir/Calculus.lean"; then
    echo "Mutation $name did not change Calculus.lean" >&2
    exit 1
  fi
  (cd "$dir" && lake build Calculus)
  if run_spec "$dir" Calculus "$dir/spec.log"; then
    echo "Specification accepted mutation $name" >&2
    exit 1
  fi
  cat "$dir/spec.log"
  test "$(grep -c 'error:' "$dir/spec.log")" -eq 1
  grep -F "$expected" "$dir/spec.log"
  echo "Rejected mutation $name."
}

mutate imp-reversed 'spec: equation imp does not hold by rfl' \
  'def imp (p q : Formula) : Formula := disj (neg p) q' \
  'def imp (p q : Formula) : Formula := disj (neg q) p'
mutate substF-ignores-sigma 'spec: equation substF var does not hold by rfl' \
  '  | var i => σ i' '  | var i => var i'
mutate mp-minor-premise 'spec: type of Principia.Derives.mp differs' \
  'Derives (imp p q) → Derives p → Derives q' \
  'Derives (imp p q) → Derives q → Derives q'
mutate assoc-reassociated 'spec: type of Principia.Derives.assoc differs' \
  '(disj p (disj q r)) (disj q (disj p r))' \
  '(disj p (disj q r)) (disj (disj p q) r)'
mutate extra-schema 'spec: constructors of Principia.Derives are' \
  '  | mp {p q}' '  | any (p) : Derives p
  | mp {p q}'
mutate extra-connective 'spec: constructors of Principia.Formula are' \
  '  | disj : Formula → Formula → Formula' \
  '  | disj : Formula → Formula → Formula
  | conj : Formula → Formula → Formula' \
  '  | disj p q => disj (substF σ p) (substF σ q)' \
  '  | disj p q => disj (substF σ p) (substF σ q)
  | conj p q => conj (substF σ p) (substF σ q)' \
  '  | disj p q => holds v p ∨ holds v q' \
  '  | disj p q => holds v p ∨ holds v q
  | conj p q => holds v p ∧ holds v q'
echo 'Calculus specification checked in three modules; six coordinated changes rejected.'
