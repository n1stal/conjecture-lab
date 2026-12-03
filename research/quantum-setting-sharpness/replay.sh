#!/usr/bin/env bash
# Portable serial replay of the exact checked source, after installing
# the pinned Lean/Mathlib dependencies described in README.md.
set -euo pipefail
root="$(cd "$(dirname "$0")" && pwd)"
cd "$root"
[[ -d .lake/packages/mathlib ]] || {
  echo "Install the pinned Mathlib dependencies first: lake update; lake exe cache get" >&2
  exit 2
}
[[ "$(git -C .lake/packages/mathlib rev-parse HEAD)" == "fc4f59e577feb1a4956671bc04ac18aaaf8cd842" ]] || {
  echo "Unexpected Mathlib revision" >&2; exit 2;
}
lean --version
(cd lean;sha256sum -c SOURCE-SHA256SUMS)
cd lean
export LEAN_PATH="$PWD:$(printf '%s\n' "$root"/.lake/packages/*/.lake/build/lib/lean | paste -sd:)"
while IFS= read -r m;do
  [[ -n "$m" ]] || continue
  h=$(sha256sum "$m.lean"|awk '{print $1}')
  echo "CHECK $m $h"
  lean -DwarningAsError=true -R . -j1 -M"${LEAN_MEM_MB:-1400}" -o "$m.olean" "$m.lean" 2>&1 | tee "$m.replay.log"
  if grep -q sorryAx "$m.replay.log";then echo "Unexpected sorryAx: $m" >&2;exit 1;fi
  echo "PASS $m"
done < MODULES.txt
