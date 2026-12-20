#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-only
"""Put the independently checked model format in a copy of the full entry.

Neither the text prediction algorithm nor the coding order changes. Keep
the original build, compiler and programming language flags intact.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import re, shutil, sys, subprocess

HERE=Path(__file__).resolve().parents[1]
UP=HERE/'inputs/stock'
CODEC=HERE.parent/'weight-codec'
BLOB='weights-poc8m_w2048_tf2t3_pruned_v5k_np2.c5'
STOCK_HASH='06e64067bbbf113f0c4b547074ed54b9373f228bb62f6a73b603cbeac83a5508'
PACKED_HASH='3008727a534a45d8899a2adef0c43acd3eed93ff3dfb8d80dc9d14c22cac4a84'
HEADERS='aux.h bank.h calibrate.h choose.h code.h codec.h fit.h joint.h kernels.h match.h moments.h neighbors.h range.h refine.h tensors.h'.split()
def ensure(v,s):
    if not v: raise RuntimeError(s)
def single(source,old,new):
    ensure(source.count(old)==1,'template mismatch '+old)
    return source.replace(old,new)

def stage(name,bare=False):
    ensure(re.fullmatch('wc(-[a-z0-9]+)?',name) is not None, 'invalid trial id')
    ensure(sha256((UP/BLOB).read_bytes()).hexdigest()==STOCK_HASH,'unrecognized control')
    wc=(CODEC/'build/model.wc').read_bytes()
    ensure(sha256(wc).hexdigest()==PACKED_HASH, 'stream mismatch')
    stamp=(CODEC/'build/stamp.txt').read_text().strip()
    ensure(stamp=='0x08a2a60b6501788fULL','unexpected stamp')
    target=HERE/'inputs'/name
    subprocess.run([sys.executable,'-B',str(CODEC/'bridge.py'),'direct',str(UP)],cwd=HERE,check=True)
    cpp=(HERE/'build/direct.cpp').read_text()
    ensure(cpp==(CODEC/'build/direct.cpp').read_text(),'regeneration mismatch')
    cpp=single(cpp, '#include "codec.h"', '#include "storage/codec.h"')
    cpp=cpp.split('#ifndef WC_LIBRARY\n')[0]
    cpp=("// GPL-3.0-only. Adapted from Brainfreeze on 2026-12-20 by Codex.\n"
         "// Only the storage of the fixed weights has changed.\n"
         f"#define WC_FNV {stamp}\n#define WC_FAST\n#define WC_LIBRARY\n"
         + ('#define WC_BARE\n' if bare else '') +cpp)
    shutil.copytree(UP,target)
    (target/BLOB).write_bytes(wc)
    d=target/'src/tf1'
    (d/'weights_io_compressed.cpp').write_text(cpp)
    (d/'storage').mkdir()
    for header in HEADERS:
        shutil.copyfile(CODEC/header,d/'storage'/header)
    for filename in ('src/transformer.h','src/tf1/weights_io.h'):
        path=target/filename
        path.write_text(path.read_text().replace('0xd9a7e2cfa83ce2c0ULL',stamp))
    shutil.copyfile(HERE.parent/'NOTICE.md',target/'WEIGHT-NOTICE.md')
    print(target)

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--bare',action='store_true')
    a.add_argument('name')
    opts=a.parse_args()
    stage(opts.name,opts.bare)
