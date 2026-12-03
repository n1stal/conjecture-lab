#!/usr/bin/env bash
# Rebuild only from submitted source and already built pinned dependency libraries.
# Set CHECK_COMPARATOR=1 for the local pinned-toolchain export comparison.
set -euo pipefail
SRC=$(cd "$(dirname "$0")" && pwd)
LEAN=$(command -v "${LEAN:-lean}")
: "${LEAN_DEPS_PATH:?Provide colon-separated built library directories for the pinned Mathlib dependency graph}"
DEPS=$LEAN_DEPS_PATH
export PATH="$(dirname "$LEAN"):$PATH"
TMP=$(mktemp -d "${TMPDIR:-/tmp}/platypus-all-profile-port.XXXXXX")
trap 'rm -rf "$TMP"' EXIT
mkdir -p "$TMP/src" "$TMP/proof" "$TMP/challenge-src" "$TMP/challenge"
while read -r m; do cp "$SRC/$m.lean" "$TMP/src/$m.lean"; done < "$SRC/modules.txt"
cp "$SRC/Challenge.lean" "$TMP/challenge-src/Challenge.lean"
"$LEAN" --version
cd "$TMP/src"
while read -r m; do
  echo "=== $m ==="
  LEAN_PATH="$TMP/proof:$DEPS" nice -n 10 "$LEAN" -DwarningAsError=true -j 1 -o "$TMP/proof/$m.olean" "$m.lean"
done < "$SRC/modules.txt"
# No proof-project output or imports on this independent statement path.
cd "$TMP/challenge-src"
LEAN_PATH="$DEPS" "$LEAN" -o "$TMP/challenge/Challenge.olean" Challenge.lean
echo 'PASS module-system proof and independent Challenge elaboration'
if [[ ${CHECK_COMPARATOR:-0} == 1 ]]; then
  # Exact built-in / primitive target closure from Lake.CLI.Check at Lean 4.36.0.
  targets=(Quot Quot.mk Quot.lift Quot.ind PlatypusPPT.General.palomar_main_result propext Classical.choice Quot.sound Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam)
  LEAN_PATH="$TMP/challenge:$DEPS" leanexport Challenge -- "${targets[@]}" > "$TMP/challenge.ndjson"
  LEAN_PATH="$TMP/proof:$DEPS" leanexport Solution -- "${targets[@]}" > "$TMP/solution.ndjson"
  cd "$SRC"
  lake comparator --config comparator.json --challenge-from-export "$TMP/challenge.ndjson" --solution-from-export "$TMP/solution.ndjson"
fi
