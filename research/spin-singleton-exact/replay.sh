#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"
OUT="${1:-$(mktemp -d)}"
mkdir -p "$OUT"
OUT="$(cd "$OUT" && pwd)"
if find "$OUT" -maxdepth 1 -name '*.olean' -print -quit | grep -q .; then
  echo "Replay output must be fresh (no .olean files): $OUT" >&2
  exit 1
fi
if [[ -z "${LEAN_BIN:-}" || -z "${LEAN_DEP_PATH:-}" ]]; then
  # In a normal clone, run lake update / lake exe cache get once beforehand.
  LEAN_BIN="$(lake env which lean)"
  LEAN_DEP_PATH="$(lake env printenv LEAN_PATH)"
fi
export LEAN_PATH="$OUT:$LEAN_DEP_PATH"
"$LEAN_BIN" --version
while IFS= read -r m; do
  [[ -n "$m" ]] || continue
  echo "CHECK $m"
  "$LEAN_BIN" -j "${LEAN_THREADS:-2}" -DwarningAsError=true -o "$OUT/$m.olean" "$ROOT/$m.lean"
done < "$ROOT/MODULES.txt"
echo "Fresh source replay complete: $OUT"
