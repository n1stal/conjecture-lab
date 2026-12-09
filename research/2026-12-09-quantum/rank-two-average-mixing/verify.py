#!/usr/bin/env python3
"""Exact seed and finite sanity checks for the infinite rank-two AM construction.
No external libraries; the infinite conclusion follows from the mathematical
modular-decoding argument, not from these optional finite checks."""
from itertools import product
from math import isqrt

F = [1,1,-1,-1,-1,1,-1,1,-1,1,1,-1,-1,1,1,-1]
G = [1,1,1,-1,1,1,-1,-1,1,-1,-1,-1,-1,-1,-1,-1]
D = frozenset(range(4,12))
EXPECTED = [
    (0, 2, 0),
    (2, -2, -4),
    (-2, -4, 0),
    (4, 0, -4),
    (0, -2, 0),
    (-2, -2, 4),
    (-2, 0, 0),
    (0, 0, -4),
    (0, -4, 0),
    (2, 0, -4),
    (-2, -2, 0),
    (-4, 2, 4),
    (0, 0, 0),
    (-2, 0, 4),
    (-2, 2, 0),
    (0, 2, 4),
]

def chi(x, y):
    return (-1)**((x & y).bit_count())

def wht(f):
    a = list(f)
    h = 1
    while h < len(a):
        for start in range(0, len(a), 2*h):
            for j in range(start, start+h):
                a[j], a[j+h] = a[j]+a[j+h], a[j]-a[j+h]
        h *= 2
    return a

def seed():
    aa, bb = wht(F), wht(G)
    assert all(z % 2 == 0 for z in aa + bb)
    actual = [(-aa[x]//2, -bb[x]//2,
               sum(F[y]*chi(x,y) for y in D))
              for x in range(16)]
    assert actual == EXPECTED
    assert len(set(actual)) == 16
    assert all(a%2==b%2==0 and abs(b)<=4 and d in (-4,0,4)
               for a,b,d in actual)
    assert F[0] == G[0] == 1 and actual[0][2] == 0
    return actual

def extend(f,g):
    n=len(f)
    # y=0,1,2,3 are the newest two bits; old x occupies lower bits.
    bend=[1,1,1,-1]
    fp=[f[x]*bend[y] for y in range(4) for x in range(n)]
    gp=[g[x]*bend[y] for y in range(4) for x in range(n)]
    assert fp[n] == gp[2*n] == 1
    fp[n] *= -1
    gp[2*n] *= -1
    assert fp[0] == gp[0] == fp[2*n] == 1
    return fp,gp

def check_level(r):
    f,g=F[:],G[:]
    for _ in range(r):
        f,g=extend(f,g)
    n=len(f)
    toggle=D | {n//2}
    c=[-v if x in toggle else v for x,v in enumerate(f)]
    assert c[0] == 1 and f[0] == 1
    a,b,cc=map(lambda h: wht([int(v==-1) for v in h]),(f,g,c))
    signatures=[]
    for x in range(n):
        delta=cc[x]-a[x]
        disc=delta*delta+4*b[x]*b[x]
        assert a[x]%2==b[x]%2==1
        assert abs(delta) in (1,3,5) and disc%8==5
        assert isqrt(disc)**2 != disc
        signatures.append((a[x]+cc[x],disc))
    assert len(set(signatures))==n
    assert b[0]>0 and cc[0]-a[0]==1
    print(f"r={r}: {2*n} vertices, {n} distinct irreducible quadratic blocks")

if __name__ == "__main__":
    seed()
    print("Exact 16-key seed PASS")
    for r in range(1,6):
        check_level(r)
