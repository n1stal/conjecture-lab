#!/usr/bin/env python3
"""Replay the full Bell facet directly on raw joint probabilities over F_2."""
from pathlib import Path
import json

here = Path(__file__).resolve().parent
dat = json.loads((here / 'data.json').read_text())
A, B = dat['A'], dat['B']
pos = [(A.index(v), B.index(v)) for v in dat['S']]
neg = [(A.index(v), B.index(w)) for v,w in dat['ori']]
strategies = (here / 'full-facet-960.txt').read_text().splitlines()
assert len(strategies) == 960 and len(pos) == 6 and len(neg) == 36
basis = {}
for lineno, line in enumerate(strategies, 1):
    alice,bob = line.split()
    assert len(alice) == len(bob) == 10
    assert set(alice+bob) <= set("0123")
    score = sum(alice[x] == bob[y] for x,y in pos) - sum(alice[x] == bob[y] for x,y in neg)
    assert score == 5, (lineno,score)
    # The deterministic table has a single unit entry per setting pair.
    v = sum(1 << (((10*x+y)*4+int(alice[x]))*4+int(bob[y]))
            for x in range(10) for y in range(10))
    while v:
        k = v.bit_length()-1
        if k not in basis:
            basis[k]=v
            break
        v ^= basis[k]
    assert v, ("dependent table",lineno)
print(f"PASS: {len(basis)} tight raw 1600-coordinate deterministic joint tables, independent over F_2.")
