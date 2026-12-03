#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
ROOT="$PWD"
LEAN="${LEAN:-lean}"
if [[ -z "${MATHLIB_LEAN_PATH:-}" ]]; then
  shopt -s nullglob
  deps=("$ROOT"/.lake/packages/*/.lake/build/lib/lean)
  [[ ${#deps[@]} -gt 0 ]] || { echo "Missing pinned Lake dependency cache (lake exe cache get)."; exit 2; }
  MATHLIB_LEAN_PATH=$(IFS=:; echo "${deps[*]}")
fi
out=$(mktemp -d "${TMPDIR:-/tmp}/tran-volume-replay.XXXXXXXX")
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$MATHLIB_LEAN_PATH"
printf 'Fresh source-only strict replay
'
"$LEAN" --version
cd "$ROOT/lean"
count=0
while IFS= read -r m; do
  p="${m//./\/}"
  mkdir -p "$out/$(dirname "$p")"
  printf 'BUILD %s
' "$m"
  "$LEAN" -j1 -DwarningAsError=true -o "$out/$p.olean" "$p.lean"
  count=$((count+1))
  printf 'PASS %s
' "$m"
done < "$ROOT/BUILD_ORDER.txt"
printf 'ALL %d LOCAL MODULES STRICT PASS
' "$count"
