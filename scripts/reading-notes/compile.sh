#!/bin/bash
set -euo pipefail
export TERM=dumb LC_ALL=C.UTF-8
export TEXMFVAR=/tmp/tex-cache TEXMFCONFIG=/tmp/tex-config TEXMFHOME=/tmp/tex-home
export HOME=/tmp/user
mkdir -p "$TEXMFVAR" "$TEXMFCONFIG" "$TEXMFHOME" "$HOME"
export openin_any=p openout_any=p
export SOURCE_DATE_EPOCH=1700000000
compile_manuscript() {
    local k=$1 engine=$2 run
    (
        cd "$k"
        for run in 1 2 3;do
            timeout 26s "$engine" -file-line-error -interaction=nonstopmode -halt-on-error -no-shell-escape -synctex=1 -jobname main paper.tex >"pass$run.log" 2>&1 || { echo "Failed $k $run"; tail -5 "pass$run.log" ; exit 1; }
            if [ "$run" -ge 2 ] && ! grep -qiE 'Label\\(s\\) may have changed|undefined references|rerun to get' "pass$run.log"; then break; fi
        done
        test -f main.synctex.gz && test -f main.pdf && echo "Compiled $k $engine $run"
    )
}
export -f compile_manuscript
xargs -r -n2 -P2 bash -c 'compile_manuscript "$@"' xargs-child <list.tsv
