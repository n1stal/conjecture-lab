#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake env bash -c '
set -euo pipefail
out="$(mktemp -d)"
trap '''rm -r "$out"''' EXIT
export LEAN_PATH="$out:${LEAN_PATH:-}"
while IFS= read -r f; do
  echo "Checking $f"
  lean -DwarningAsError=true -o "$out/${f%.lean}.olean" "$f"
done < Modules.txt
'
