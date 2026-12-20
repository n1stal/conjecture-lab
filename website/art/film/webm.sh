#!/usr/bin/env bash
# A smaller alternate for players with native VP9 and Opus support.
set -euo pipefail
cd "$(dirname "$0")/../.."
ffmpeg -v error -y -i public/film.mp4 -i art/audio/score.wav \
  -map 0:v:0 -map 1:a:0 -vf scale=1280:720:flags=lanczos,format=yuv420p \
  -c:v libvpx-vp9 -b:v 0 -crf 26 -deadline good -row-mt 1 -cpu-used 3 \
  -threads 4 -tile-columns 2 -g 60 -c:a libopus -b:a 136k -t 36 \
  -metadata title="Where does a proof begin?" -metadata artist="Conjecture Lab" \
  public/film.next.webm
mv public/film.next.webm public/film.webm
