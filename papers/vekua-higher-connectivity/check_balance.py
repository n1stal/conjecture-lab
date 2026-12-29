#!/usr/bin/env python3
"""Check exact algebraic identities for selected polygon orders; not an IFT test."""
from fractions import Fraction as Q

def checks(m, mutation=False):
    x = Q(1, 10)**m
    t = Q(m-1, m+1)
    s = -t*x
    B = -Q(m-1, 2)*(1-x*x)/(1+t*x*x)
    K = B*x/s
    T = x/s+x*s-1-x*x
    Tp = x*(1-1/(s*s))
    sp = -T/(B*Tp)
    f = B+Q(m-1, 2)+(-1 if mutation else 1)*m*s*x/(1-s*x)
    fprime = 1+m*x*sp/(1-s*x)**2
    eps = (1+t)*x/(1-x)
    return (
        B < 0 < K and -1 < s < 0,
        K*s == B*x,
        K*(1+s*s) == B*(1+x*x)+m*(1-x*x),
        B*T == m*(1-x*x),
        T == -(1+t)*(1/t+x*x),
        sp > 0,
        f == 0,
        fprime > 1,
        2*eps+eps*eps < Q(1, 20),
    )

orders = tuple(range(2, 101)) + (127, 256)
for m in orders:
    assert all(checks(m)), (m, checks(m))
    assert checks(m, mutation=True)[6] is False, m
print(f"PASS: {len(orders)} polygon orders, {9*len(orders)} exact checks, "
      f"{len(orders)} period-sign mutations rejected.")

