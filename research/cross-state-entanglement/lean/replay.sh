#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
here="$PWD"
if [[ -z "${LEAN_BIN:-}" || -z "${LEAN_DEPS:-}" ]]; then
  LEAN_BIN="$(lake env which lean)"
  LEAN_DEPS="$(lake env printenv LEAN_PATH)"
fi
# Only pinned dependency build directories. No previous project objects.
P=""
IFS=: read -ra DS <<< "$LEAN_DEPS"
for dir in "${DS[@]}"; do
  [[ -n "$dir" ]] || continue
  abs="$(realpath "$dir")"
  [[ "$abs" != "$here/.lake/build/lib/lean" && "$abs" != "$here" ]] || continue
  P="${P:+$P:}$abs"
done
modules=(PlatypusCore PlatypusMaps PlatypusTensor PlatypusChannel PlatypusVectors PlatypusSend PlatypusWitnessBase PlatypusWitnessPT PlatypusInput PlatypusPowers PlatypusDistill PlatypusProtocol PlatypusConsequences WeightedBase WeightedDiag GeneralChannel GeneralSendCore CounterAmp GeneralSend CountSpace RecordSend ProtocolData ProfileRoot GeneralConverse ProfileEntropy ProfileWitness ProfilePrep ProfileReach TypeCombinatorics TypeCompression CrossWords TypeRows PhysicalTypeRows IidTypes ProfileAchieve ProfileCapacity LocalSimulation SupportSimulation CrossRoot CrossEntropy CrossPhysical CrossTilting CrossDistillConverse CrossDistillAchieve CrossDistillCapacity CrossCostWitness CrossCostAsymptotic CrossCostConverse CrossLOCC CrossCyclic CrossWordEnsemble CrossGoodRank CrossApproxError CrossCostAchieve CrossSolution)
tmp="${FRESH_BUILD_DIR:-$(mktemp -d)}"
if [[ ! -d "$tmp" ]]; then mkdir -p "$tmp"; fi
tmp="$(realpath "$tmp")"
# Resume only an isolated replay created by this script with matching exact sources.
if [[ ! -f "$tmp/.fresh-source-run" ]]; then
  if [[ -n "$(ls -A "$tmp")" ]]; then echo "Refusing nonempty initial replay directory";exit 1;fi
  touch "$tmp/.fresh-source-run"
  for mod in "${modules[@]}"; do cp "$mod.lean" "$tmp/"; done
else
  for mod in "${modules[@]}"; do cmp "$mod.lean" "$tmp/$mod.lean"; done
fi
echo "ISOLATED BUILD: $tmp"
"$LEAN_BIN" --version
cd "$tmp"
export LEAN_PATH="$tmp:$P"
for mod in "${modules[@]}"; do
  if [[ -f "$mod.pass" && -f "$mod.olean" ]]; then echo "$mod PASS (earlier stage of same isolated replay)"; continue; fi
  if [[ "${GUARD_MEMORY:-0}" == 1 ]]; then
    a="$(awk '/MemAvailable/{print $2}' /proc/meminfo)"
    for try in {1..12}; do
      [[ "$a" -ge 5767168 ]] && break
      sleep 5
      a="$(awk '/MemAvailable/{print $2}' /proc/meminfo)"
    done
    if [[ "$a" -lt 5767168 ]]; then echo "GUARD START HOLD available=$a";exit 88;fi
  fi
  echo "=== $mod $(date -u +%FT%TZ) ==="
  nice -n 10 "$LEAN_BIN" -DwarningAsError=true -j 1 -o "$mod.olean" "$mod.lean" > "$mod.log" 2>&1 &
  p=$!
  trap 'kill "$p" 2>/dev/null || true; wait "$p" 2>/dev/null || true' INT TERM EXIT
  weak=0
  if [[ "${GUARD_MEMORY:-0}" == 1 ]]; then
    while kill -0 "$p" 2>/dev/null; do
      sleep 2
      a="$(awk '/MemAvailable/{print $2}' /proc/meminfo)"
      rss="$(ps -o rss= -p "$p" | tr -d ' ' || true)"
      if [[ "${rss:-0}" -gt 2621440 ]]; then echo "GUARD STOP rss=$rss";kill "$p" 2>/dev/null || true;wait "$p" || true;exit 89;fi
      if [[ "$a" -lt 4194304 ]]; then weak=$((weak+1)); else weak=0; fi
      if [[ "$weak" -ge 3 ]]; then echo "GUARD STOP available=$a rss=$rss"; kill "$p" 2>/dev/null || true;wait "$p" || true;exit 89;fi
    done
  fi
  code=0
  wait "$p" || code=$?
  trap - INT TERM EXIT
  cat "$mod.log"
  if [[ "$code" -ne 0 ]]; then exit "$code";fi
  if grep -q 'sorryAx' "$mod.log"; then echo "Forbidden sorryAx dependency $mod";exit 1;fi
  touch "$mod.pass"
  echo "$mod PASS"
done
echo "ALL ${#modules[@]} FRESH SOURCE MODULES PASS"
