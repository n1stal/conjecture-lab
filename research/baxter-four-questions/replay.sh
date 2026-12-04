#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
: "${LEAN:?Set LEAN to the pinned Lean 4.36.0 executable}"
: "${MATHLIB_LEAN_PATH:?Set MATHLIB_LEAN_PATH to the dependency-only pinned Mathlib and package build roots}"
sha256sum -c SOURCE-MANIFEST.sha256
out="${1:-$(mktemp -d -t baxter-fresh.XXXXXXXX)}"
mkdir -p "$out"
out="$(cd "$out" && pwd)"
if [ -e "$out/objects" ] || [ -e "$out/logs" ]; then
  echo 'Choose an empty output directory; refusing reused proof objects.' >&2
  exit 1
fi
export BAXTER_OBJECTS="$out/objects" BAXTER_LOGS="$out/logs"
while IFS= read -r module; do
  [ -z "$module" ] || python3 check-one.py "$module"
done < MODULES.txt
echo "Fresh strict replay completed in $out"

