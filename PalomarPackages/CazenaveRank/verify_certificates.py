#!/usr/bin/env python3
"""Independent integer-only replay of the finite certificates in PolyCert.lean."""
import itertools
import pathlib
import re

source = pathlib.Path(__file__).with_name("PolyCert.lean").read_text()
def array(name):
    return list(map(int, re.search(r"def " + name + r" : Array ℕ := #\[([^\]]+)\]", source).group(1).split(",")))

K = 100_000
Q = 10_000_000
L, C, B, T, U = map(array, ("lower", "bound", "hub", "root", "upper"))
assert len(L) == len(C) == len(B) == len(T) == len(U) == 55
for D in range(1, 55):
    a, b, x = L[D], C[D], T[D]
    p = a*x**3-b*x*x*Q-a*x*Q**2+K*Q**3
    q = 3*a*x*x-2*b*x*Q-a*Q**2
    assert a*a*D <= K*K and x <= 25*Q and 2*a*x >= b*Q
    assert abs(25*Q*q) <= p
    assert 2*D*B[D] <= (D-1)*K+2*D*a and b <= B[D]
for r in range(55):
    assert U[r]**2 >= K*K*r
assert 141421**2 <= 2*K*K

def th(r):
    return 3*U[r]+2*K-3*141421

def base(r,n,D):
    return r*C[D]+(n-r)*L[D]

def gain(r,n,D):
    g=2*(B[D]-C[D])
    return g if r==n else min(g,K-L[D])

res=[]
pairs=0
for n in range(3,55):
    for r in range(2,n+1):
        pairs+=1
        assert base(r,n,n-2)>=th(r)
        if base(r,n,n-1)+gain(r,n,n-1)<th(r):
            res.append((r,n))
assert res == [(n,n) for n in range(3,10)]
print(f"{pairs} rank/order pairs; exceptional pairs: {res}")

for D in range(2,9):
    minimum=None
    count=0
    for degrees in itertools.combinations_with_replacement(range(D),D):
        if degrees.count(0)>1 or sum(degrees)%2:
            continue
        w=[L[d+1] for d in degrees]
        s=2*L[D]*sum(w)+sum(wi*sum(w[::-1][:d]) for d,wi in zip(degrees,w))
        assert s>=K*th(D+1)
        count+=1
        minimum=s if minimum is None else min(minimum,s)
    print(f"n={D+1}: {count} eligible degree lists, min scaled doubled bound {minimum}, threshold {K*th(D+1)}")
print("All integer certificates passed.")
