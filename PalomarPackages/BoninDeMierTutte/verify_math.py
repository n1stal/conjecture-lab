#!/usr/bin/env python3
"""Independent exact witness computation from the literal north-step bases."""
from collections import Counter

P0,Q0 = "EENEEENNEN","NNEENNEEEE"
P1,Q1 = "EENEENENEN","NNENEENEEE"
def mask(w):
    return sum(1<<i for i,c in enumerate(w) if c=="N")
def height(b,k):
    return (b&((1<<k)-1)).bit_count()
def corners(w,pattern):
    return [(k-w[:k].count("N"),w[:k].count("N")) for k in range(1,len(w)) if w[k-1:k+1]==pattern]
def bases(P,Q):
    p,q=mask(P),mask(Q)
    assert p.bit_count()==q.bit_count()==4
    assert all(height(p,k)<height(q,k) for k in range(1,10))
    return [b for b in range(1<<10) if b.bit_count()==4 and
            all(height(p,k)<=height(b,k)<=height(q,k) for k in range(11))]
def ranktable(B):
    return [max((s&b).bit_count() for b in B) for s in range(1<<10)]
def simple_flats(R):
    return [s for s in range(1<<10) if s.bit_count()==3 and R[s]==2 and
            all(R[s^(1<<i)]==2 if s>>i&1 else R[s|(1<<i)]>2 for i in range(10))]
assert all(not(a<c and b>d) for a,b in corners(Q0,"EN") for c,d in corners(P0,"NE"))
R0,R1=ranktable(bases(P0,Q0)),ranktable(bases(P1,Q1))
C0=Counter((s.bit_count(),r) for s,r in enumerate(R0))
C1=Counter((s.bit_count(),r) for s,r in enumerate(R1))
assert C0==C1
assert not simple_flats(R0)
assert 7 in simple_flats(R1)
print("PASS: equal rank distributions, no mixed pair in M, nonisomorphic.")
for k in range(11):
    print(k,*(C0[(k,r)] for r in range(5)))
