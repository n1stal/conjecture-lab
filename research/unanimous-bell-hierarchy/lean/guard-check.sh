#!/usr/bin/env bash
set -uo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
cd "$here"
export LEAN_PATH="$here:$(printf '%s\n' /workspace/shared/pnp-78197/repo/lean/.lake/packages/*/.lake/build/lib/lean | paste -sd:)"
avail(){ awk '/^MemAvailable:/{print $2}' /proc/meminfo; }
for mod in "$@"; do
  start=$(avail)
  if (( start<5767168 )); then echo "GUARD PRE $mod: ${start}kB"; exit 77; fi
  echo "CHECK $mod $(sha256sum "$mod.lean" | cut -d" " -f1) start=${start}kB"
  nice -n 13 /workspace/shared/pnp-78197/lean-4.36.0-linux/bin/lean -DwarningAsError=true -j1 -M2500 -R . -o "$mod.olean" "$mod.lean" > "$mod.log" 2>&1 &
  p=$!
  low=0
  max=0
  begin=$(date +%s)
  while kill -0 "$p" 2>/dev/null; do
    r=$(awk '/^VmRSS:/{print $2}' "/proc/$p/status" 2>/dev/null || true)
    r=${r:-0}
    (( r>max )) && max=$r
    a=$(avail)
    if (( a<4194304 )); then low=$((low+1)); else low=0; fi
    if (( low>=3 || r>2621440 )); then
      kill -TERM "$p" 2>/dev/null || true
      wait "$p" 2>/dev/null || true
      echo "GUARD STOP $mod available=${a}kB rss=${r}kB"
      exit 78
    fi
    sleep 1
  done
  wait "$p"; ec=$?
  sess=$(($(date +%s)-begin))
  echo "END $mod exit=$ec elapsed=${sess}s maxRSS=${max}kB available=$(avail)kB"
  if (( ec != 0 )); then grep -A 14 -E "^.*.lean:[0-9]+:[0-9]+: error" "$mod.log" | head -n 400; exit "$ec"; fi
  sha256sum "$mod.lean" > "$mod.good-sha"
  cat "$mod.log"
done
