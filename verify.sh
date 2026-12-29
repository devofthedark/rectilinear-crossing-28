#!/usr/bin/env bash
# Check the proof from a fresh clone. Needs Linux, bubblewrap and Lean (see lean-toolchain).
# Do not run it as root.
set -euo pipefail
cd "$(dirname "$0")"
[ "$(id -u)" -ne 0 ] || { echo "Run this as an ordinary user, not as root." >&2; exit 1; }
[ ! -e .lake ] || { echo "Start from a fresh clone, without a .lake folder." >&2; exit 1; }
echo "commit $(git rev-parse HEAD)"
lean --version
lake exe cache get

# 1. Comparator: Solution proves the statement of Challenge, with the three standard axioms only.
#    --paranoid replays the proof in the independent kernels as well as in Lean's own.
lake comparator --config comparator.json --paranoid

# 2. The statement of Challenge is that of Leaps in Bounds, by Iff.rfl.
lake build K28.Match

# 3. A false claim has to be refused: the same proof does not show 7235.
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
sed 's/7234 ≤ Set.ncard/7235 ≤ Set.ncard/' Solution.lean > "$work/Wrong.lean"
! cmp -s Solution.lean "$work/Wrong.lean"
if lake env lean --root="$work" "$work/Wrong.lean" > "$work/log" 2>&1; then
  echo "The false claim 7235 was accepted" >&2
  exit 1
fi
grep -i 'mismatch' "$work/log"
echo "PASS  Every check succeeded."
