#!/usr/bin/env bash
set -euo pipefail
ROOT=$(cd "$(dirname "$0")" && pwd)
cd "$ROOT"
OUT=${F16_OUTPUT_ROOT:-$(mktemp -d)}
mkdir -p "$OUT"
if [[ -e "$OUT/objects" || -e "$OUT/logs" ]]; then
  echo "Refusing existing output object/log paths: $OUT" >&2; exit 2
fi
export F16_OBJECTS="$OUT/objects" F16_LOGS="$OUT/logs"
echo "FRESH source-only proof build at $OUT"
while read -r module; do
  [[ -z "$module" ]] && continue
  ./check-one.py "$module"
done < MODULES.txt
cat "$F16_LOGS/MasterGap.log"
cat "$F16_LOGS/ShannonStrong.log" "$F16_LOGS/RenyiLow.log" "$F16_LOGS/StrongSolution.log"
printf 'FRESH PASS %s/%s modules\n' "$(find "$F16_LOGS" -name '*.good-sha' | wc -l)" "$(wc -l < MODULES.txt)"
