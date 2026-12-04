#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
fresh="${FRESH_OUT:-$(mktemp -d)}"
mkdir -p "$fresh"
if find "$fresh" -name '*.olean' -print -quit |grep -q .; then
  echo 'Fresh replay requires an initially empty compilation directory' >&2;exit 1
fi
export OUT="$fresh"
for name in $(cat MODULES.txt); do
  ./check-one.sh "$name"
done
echo "FRESH SOURCE-ONLY PASS $(wc -l < MODULES.txt)/$(wc -l < MODULES.txt)"
echo "Checks: -DwarningAsError=true -j1; no sorryAx; final three standard axioms only"
