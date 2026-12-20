#!/bin/bash
# SPDX-License-Identifier: GPL-3.0-only
# Verify the two reference files as data. Neither file is made executable.
set -euo pipefail
export LC_ALL=C
source_tree=$(realpath "${1:?pass a checkout of the upstream repository}")
program=$(realpath "${2:?pass a copy of the released comp9}")
archive=$(realpath "${3:?pass a copy of the released archive9}")
cd "$(dirname "$0")"
sha256sum --quiet -c SOURCES.sha256
commit=d793f0b97684193c74e43c39b58636a5fb874191
test "$(git -C "$source_tree" rev-parse "$commit^{commit}")" = "$commit"
mkdir assets matched/{build,inputs,results}
mkdir matched/inputs/stock
install -m 600 "$program" assets/comp9
install -m 600 "$archive" assets/archive9
cat <<'EOF' | sha256sum -c -
8f131584ada52e09e65375004ac5f8b14ffc25232ece9054e61ab8ffef2e1131  assets/comp9
93074c96f6515808d5fc5785f39c6276449576ebff34fe558a6af0b604d823d0  assets/archive9
EOF
git -C "$source_tree" archive "$commit" | tar -xf - -C matched/inputs/stock
ln -s ../matched/inputs/stock assets/upstream
test ! -s assets/upstream/comp9.args
cp assets/upstream/install.sh matched/pin/install.sh
printf '%s  %s\n' 70b4d3a4c9b74fa82518813e2cfd1b45ae69d683c21dabb2458fb0a06e01ec0f matched/pin/install.sh | sha256sum -c -
make -C weight-codec -j1 test
python3 -B matched/tools/stage.py wc
python3 -B verify.py --weights
