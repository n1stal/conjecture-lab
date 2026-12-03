#!/usr/bin/env python3
"""Exact normalized integer-ray certificate for the 64 exclusion bases."""
from itertools import product
from pathlib import Path
import json
P=Path(__file__).resolve().parent
I=[[int(x==i) for x in range(4)] for i in range(4)]
H=[[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]]
K=[[-1,1,1,1],[1,-1,1,1],[1,1,-1,1],[1,1,1,-1]]
M=[I,H,K]
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
R=[r for r in product((-1,0,1),repeat=4) if any(r) and next(x for x in r if x)==1]
def find(a,b,c):
    for w4 in R:
        if dot(a,w4) or dot(b,w4) or dot(c,w4):continue
        for w1 in R:
            if dot(a,w1) or dot(w4,w1):continue
            for w2 in R:
                if dot(b,w2) or dot(w4,w2) or dot(w1,w2):continue
                for w3 in R:
                    if dot(c,w3) or dot(w4,w3) or dot(w1,w3) or dot(w2,w3):continue
                    return [list(w) for w in (w1,w2,w3,w4)]
    raise AssertionError('missing exact exclusion basis')
def verify(W):
    assert len(W)==64
    for basis in M+W:
        assert len(basis)==4
        for i in range(4):
            assert len(basis[i])==4 and dot(basis[i],basis[i])>0
            for j in range(i):assert dot(basis[i],basis[j])==0
    for n,t in enumerate(product(range(4),repeat=3)):
        for p in range(3):
            assert dot(M[p][t[p]],W[n][p])==0
            assert dot(M[p][t[p]],W[n][3])==0
    print('PASS: 3 extra bases, all 64 exclusion bases, 384 orthogonality constraints, integer exact')
def generate():
    W=[find(*(M[p][t[p]] for p in range(3))) for t in product(range(4),repeat=3)]
    verify(W)
    (P/'projectors.json').write_text(json.dumps(W,separators=(',',':'))+'\n')
if __name__=='__main__':
    import sys
    if '--verify' in sys.argv:verify(json.loads((P/'projectors.json').read_text()))
    else:generate()
