#!/usr/bin/env bash
# Single guarded strict module check against pinned dependencies only.
set -eo pipefail
cd "$(dirname "$0")"
name="$1"
root=/workspace/shared/pnp-78197
LEAN="${LEAN:-$root/lean-4.36.0-linux/bin/lean}"
DEPS="${MATHLIB_LEAN_PATH:-$(find "$root/repo/lean/.lake/packages" -maxdepth 5 -type d -path '*/.lake/build/lib/lean' |sort|paste -sd:)}"
out="$PWD/build"
if [[ -n "$OUT" ]];then out="$OUT";fi
mkdir -p "$out/logs"
avail=$(awk '/MemAvailable:/{print $2}' /proc/meminfo)
if (( avail < 5767168 )); then
 echo "RESOURCE_WAIT $avail KiB (<5.5GiB)"; exit 90
fi
if ps -eo comm | grep -qx lean; then echo 'RESOURCE_WAIT other lean process active'; exit 91; fi
date -u
log="$out/logs/$name.log"
rm -f "$out/$name.olean" "$out/$name.olean.private" "$out/$name.olean.server" "$out/$name.ir" "$out/$name.ir.sig"
export LEAN_PATH="$out:$DEPS"
nice -n10 "$LEAN" -DwarningAsError=true -j 1 -o "$out/$name.olean" "$name.lean" >"$log" 2>&1 &
pid=$!
peak=0;low=0
trap 'kill "$pid" 2>/dev/null||true; wait "$pid" 2>/dev/null||true' INT TERM
while kill -0 "$pid" 2>/dev/null; do
  rss=$(ps -o rss= -p "$pid" 2>/dev/null|tr -d ' '||true)
  if [[ -z "$rss" ]];then rss=0;fi
  ((rss>peak)) && peak=$rss || true
  avail=$(awk '/MemAvailable:/{print $2}' /proc/meminfo)
  if ((avail<4194304)); then ((low+=1));else low=0;fi
  if ((rss>2621440||low>=3)); then
    echo "RESOURCE_STOP peak=$peak KiB available=$avail KiB"
    kill "$pid" 2>/dev/null||true; wait "$pid" 2>/dev/null||true; cat "$log";exit 92
  fi
  sleep 1
done
status=0;wait "$pid"||status=$?
cat "$log";echo "END $name status=$status peakRSS=$peak KiB"
if ((status!=0)); then exit "$status";fi
! grep -E 'sorryAx|(^|:)warning:' "$log"
echo "STRICT PASS $name"
