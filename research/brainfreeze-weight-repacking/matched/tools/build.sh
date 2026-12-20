#!/bin/bash
# SPDX-License-Identifier: GPL-3.0-only
# Paired source builds. The compiler runs offline with only a fresh output writable.
set -euo pipefail
cd "$(dirname "$0")/.."
variant="${1:?pass stock or wc}"
case "$variant" in stock|wc) ;; *) exit 2 ;; esac
test -d "inputs/$variant"
tag=nistal-brainfreeze:toolchain-20260927
mkdir "build/$variant"
docker run --rm --network=none --cap-drop=ALL --security-opt=no-new-privileges \
  --pids-limit=384 --cpus=3 --memory=4g --memory-swap=4g --read-only \
  --user "$(id -u):$(id -g)" --mount "type=bind,src=$PWD/inputs/$variant,dst=/source,readonly" \
  --mount "type=bind,src=$PWD/build/$variant,dst=/work" --tmpfs /tmp:rw,size=768m \
  "$tag" /bin/bash -c '
   set -eu
   /usr/bin/time -v -o /work/compiler.txt bash /source/build.sh
   sha256sum /work/comp9'
