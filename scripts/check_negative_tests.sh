#!/usr/bin/env bash
# CL-005: every `fail_if_success` negative test in Solution.lean must fail with a type
# mismatch, not with an unknown name or another error. Three self-tests check the
# checker: a mismatch is accepted, a success is rejected and a misspelled name is
# rejected even though `fail_if_success` accepts it.
set -euo pipefail
cd "$(dirname "$0")/.."
prelude=Tests/Lean/NegativeTestPrelude.lean
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# checked_copy <Solution.lean> <output>: drop the module header and use the checker.
checked_copy() {
  python3 - "$prelude" "$1" "$2" <<'PY'
import sys
from pathlib import Path
prelude, source, out = (Path(a) for a in sys.argv[1:])
lines = source.read_text().split('\n')
if lines[0] != 'module' or lines[2] != '@[expose] public section':
    sys.exit('Unexpected module header in Solution.lean')
body = '\n'.join(lines[3:])
count = body.count('fail_if_success')
out.write_text(prelude.read_text() + '\n' + body.replace('fail_if_success', 'fail_for_mismatch'))
print(count)
PY
}

lake build Solution
count=$(checked_copy Solution.lean "$tmp/Checked.lean")
if ! lake env lean "$tmp/Checked.lean" > "$tmp/checked.log" 2>&1; then
  grep -F 'error:' "$tmp/checked.log" >&2
  echo 'A negative test failed for a reason other than a type mismatch' >&2
  exit 1
fi
echo "All $count negative tests in Solution.lean fail with a type mismatch."

# Self-tests on the checker itself.
self() {  # self <name> <expected error text or ok> <tactic>
  {
    cat "$prelude"
    echo
    sed -n '4,39p' Calculus.lean
    echo 'open Principia Principia.Formula'
    echo "example (p : Formula) : True := by"
    echo "  fail_for_mismatch $3"
    echo "  trivial"
  } > "$tmp/Self_$1.lean"
  if [[ "$2" == ok ]]; then
    lake env lean "$tmp/Self_$1.lean"
  else
    if lake env lean "$tmp/Self_$1.lean" > "$tmp/self_$1.log" 2>&1; then
      echo "Checker self-test $1 was not rejected" >&2
      exit 1
    fi
    test "$(grep -c 'error:' "$tmp/self_$1.log")" -eq 1
    grep -F "$2" "$tmp/self_$1.log"
  fi
  echo "Checker self-test $1 passed."
}
self mismatch ok 'exact (Derives.taut p : Derives p)'
self success 'negative test succeeded' 'exact True.intro'
self misspelled 'negative test failed for another reason' 'exact (Derives.tautt p : Derives p)'

# The same misspelling inside fail_if_success is accepted by Lean itself.
{
  sed -n '4,39p' Calculus.lean
  echo 'open Principia Principia.Formula'
  echo 'example (p : Formula) : True := by'
  echo '  fail_if_success exact (Derives.tautt p : Derives p)'
  echo '  trivial'
} > "$tmp/Plain.lean"
lake env lean "$tmp/Plain.lean"
echo 'Plain fail_if_success accepted the misspelled name, as expected; the checker rejects it.'
