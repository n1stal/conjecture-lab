#!/usr/bin/env python3
"""Independent exact count-vector replay for the symbolic all-odd-N construction."""
from fractions import Fraction as Q
from math import comb,factorial
import sys

def triples(n):
    return [(a,b,n-a-b) for a in range(n+1) for b in range(n-a+1)]

def add(count,j):
    c=list(count); c[j]+=1; return tuple(c)

def sub(count,j):
    c=list(count); c[j]-=1; assert c[j]>=0;return tuple(c)

def W(n):
    assert n>=3 and n%2
    m=(n-1)//2
    epsilon=Q((-1)**(m+1))
    v={}
    for c in triples(n):
        if max(c)<=m:
            v[c]=epsilon if sorted(c)==[1,m,m] else Q(0)
    for r in range(m+1,n+1):
        for c in triples(n):
            if max(c)!=r:continue
            a=c.index(r)
            u=sub(c,a)
            if r==m+1 and u.count(m)==2:
                v[c]=-epsilon/2
            else:
                v[c]=-sum((v[add(u,j)] for j in range(3) if j!=a),Q(0))
    assert len(v)==comb(n+2,2)
    for c in triples(n-1):
        assert sum(v[add(c,j)] for j in range(3))==0,(n,c)
    for c,z in v.items():
        assert all(v[d]==z for d in triples(n) if sorted(c)==sorted(d))
        r=max(c);sgn=(-1)**(n-r) if r>m else (-1)**(m+1)
        assert sgn*z>=0
    diag=3*v[(n,0,0)]
    assert diag>0
    l1=sum(abs(z)*Q(factorial(n),factorial(c[0])*factorial(c[1])*factorial(c[2]))
           for c,z in v.items())
    assert l1==diag*(2**(n-1)+comb(n-1,m))
    return Q(2**n,2**(n-1)+comb(n-1,m)),diag,l1

limit=int(sys.argv[1]) if len(sys.argv)>1 else 23
for n in range(3,limit+1,2):
    value,diag,l1=W(n)
    print(n,value,"diag",diag,"L1",l1)
