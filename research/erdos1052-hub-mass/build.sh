#!/usr/bin/env bash
# Build each module of this directory from source, in dependency order.
# The script needs the pinned formal-conjectures checkout with the merged
# LeftToSolve reductions built as the package OMAReductions.
#   OMA_FC   the checkout (default: ~/.cache/lefttosolve/formal-conjectures)
#   OUT      the directory for the new oleans (default: a new temporary directory)
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
project="${OMA_FC:-$HOME/.cache/lefttosolve/formal-conjectures}"
export PATH="$HOME/.elan/bin:$PATH"
out="${OUT:-$(mktemp -d "${TMPDIR:-/tmp}/polylog-bundle1052.XXXXXXXX")}"
mkdir -p "$out"
cd "$project"
test "$(git rev-parse --short=12 HEAD)" = 9097e2f90e66
printf 'Build directory %s\n' "$out"
count=0
while read -r mod; do
  test -n "$mod" || continue
  count=$((count + 1))
  if test -s "$out/$mod.olean" && test -f "$out/$mod.ok"; then
    printf 'Have %s\n' "$mod"
    continue
  fi
  start=$(date +%s)
  if ! nice -n 12 lake env bash -c '
      export LEAN_PATH="$1:$LEAN_PATH"
      exec lean -j1 -R "$2" -o "$1/$3.olean" "$2/$3.lean"
    ' _ "$out" "$here" "$mod" > "$out/$mod.log" 2>&1; then
    cat "$out/$mod.log"
    printf 'FAILED %s\n' "$mod"
    exit 1
  fi
  test -s "$out/$mod.olean"
  if grep -Eq 'sorryAx|error:|declaration uses .sorry' "$out/$mod.log"; then
    cat "$out/$mod.log"
    printf 'REJECTED %s\n' "$mod"
    exit 1
  fi
  touch "$out/$mod.ok"
  printf 'Checked %s (%s s)\n' "$mod" "$(( $(date +%s) - start ))"
done < "$here/order.txt"
printf 'All %s modules passed\n' "$count"
grep -h 'depends on axioms' "$out"/*.log | sort -u > "$out/axioms.txt" || true
printf 'Axiom reports: %s lines in %s\n' "$(wc -l < "$out/axioms.txt")" "$out/axioms.txt"
