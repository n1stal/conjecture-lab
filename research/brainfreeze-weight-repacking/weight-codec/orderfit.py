#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-only
"""Choose a traversal from four paid alternatives for each of the 266 blocks."""
import argparse
from collections import Counter
from pathlib import Path


def costs(path):
    parts=[line.split() for line in path.read_text().splitlines() if line.startswith('mat ')]
    if len(parts)!=266:
        raise ValueError(f'Incomplete encoder log in {path}')
    return {(int(p[1]),int(p[4])):float(p[5])+float(p[6]) for p in parts}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('logs',nargs=4,type=Path)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    pages=[costs(path) for path in args.logs]
    if len(pages[0])!=266 or not all(list(p)==list(pages[0]) for p in pages):
        raise ValueError('Different sets or orders of blocks')
    choices=[]
    gain=0
    for block,base in pages[0].items():
        best=min(range(4),key=lambda j:pages[j][block])
        # Do not change traversal for a sub-byte change within measurement noise.
        if base-pages[best][block]<.35:
            best=0
        choices.append(best)
        gain+=base-pages[best][block]
    args.output.write_bytes(bytes(choices))
    print('Choice counts',dict(sorted(Counter(choices).items())))
    print('Estimated block gain in the screen',round(gain,1),'bytes')
    print('Traversal fields in the final payload',len(choices)*2/8,'bytes')


if __name__=='__main__':
    main()
