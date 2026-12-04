#!/usr/bin/env bash
set -euo pipefail
ROOT=$(cd "$(dirname "$0")" && pwd)
cd "$ROOT"
OUT=${A38_OUTPUT_ROOT:-$(mktemp -d)}
mkdir -p "$OUT"
if [[ -e "$OUT/objects" || -e "$OUT/logs" ]]; then
  echo "Refusing existing output object/log paths: $OUT" >&2; exit 2
fi
export A38_OBJECTS="$OUT/objects" A38_LOGS="$OUT/logs"
echo "FRESH source-only proof build at $OUT"
while read -r module; do
  [[ -z "$module" ]] && continue
  ./check-one.py "$module"
done < MODULES.txt
cat "$A38_LOGS/Derivative.log" "$A38_LOGS/SmallTrig.log" "$A38_LOGS/FamilyPulse.log" "$A38_LOGS/Solution.log"
printf 'FRESH PASS %s/%s modules\n' "$(find "$A38_LOGS" -name '*.good-sha' | wc -l)" "$(wc -l < MODULES.txt)"
