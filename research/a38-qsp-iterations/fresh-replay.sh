#!/usr/bin/env bash
set -euo pipefail
ROOT=$(cd "$(dirname "$0")" && pwd)
: "${LEAN:?Set LEAN to the pinned Lean 4.36.0 executable}"
: "${MATHLIB_LEAN_PATH:?Set MATHLIB_LEAN_PATH to the pinned dependency-only object paths}"
OUT=${A38_OUTPUT_ROOT:-$(mktemp -d)}
mkdir -p "$OUT"
if [[ -e "$OUT/objects" || -e "$OUT/logs" ]]; then echo "Refusing nonempty replay object/log locations" >&2; exit 2; fi
export FPI_OBJECTS="$OUT/objects" FPI_LOGS="$OUT/logs" FPI_ORIGINAL_OBJECTS=""
cd "$ROOT/lean"
python3 check-all.py --fresh
cat "$FPI_LOGS/Solution.log" "$FPI_LOGS/FPISolution.log" "$FPI_LOGS/FPIRawStatement.log"
