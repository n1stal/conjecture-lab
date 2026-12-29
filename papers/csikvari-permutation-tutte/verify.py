#!/usr/bin/env python3
"""Independent exact certificate for the finite no-isolate bipartite examples.

Evaluate a univariate polynomial in a power-of-two radix. L1 bounds ensure
that balanced radix digits are the exact signed coefficients, not estimates.
"""
import hashlib
from fractions import Fraction as Q
from itertools import permutations
from math import factorial, lcm

def axis(k,m):
    r,s=2*m,k-m
    assert k>=1 and 0<=m<k
    # Integral denominator 2**(2*s). U,V,W,Z are the unscaled factors.
    # U=(2-x)^r (2-x^2)^s; V=x^(r+2*s);
    # W=x^r (4x-x^2)^s; Z=x^r (2+x^2)^s.
    # Total polynomial is (U-V) W' + V' (Z-W).
    # All have degree <= 2k: L1 norms U<=3^(r+s), V=1,
    # W<=5^s, Z<=3^s. Differentiation adds factor <=2k.
    # For every coefficient, absolute value <= (3^(r+s)+1)*2k*5^s
    #                                          + 2k*(3^s+5^s).
    bits=5*(r+s)+64
    B=1<<bits
    assert (3**(r+s)+1)*2*k*5**s+2*k*(3**s+5**s)<B//2
    assert bits < 100000
    U=(2-B)**r*(2-B*B)**s
    V=1<<(bits*(r+2*s))
    W=(4*B-B*B)**s << (bits*r)
    Z=(2+B*B)**s << (bits*r)
    Wd=s*(4-2*B)*(4*B-B*B)**(s-1) << (bits*r)
    if r: Wd+=(r*W)>>bits
    Vd=((r+2*s)*V)>>bits
    encoded=(U-V)*Wd+Vd*(Z-W)
    L=lcm(*range(1,4*k+1))
    value=0
    for i in range(1,4*k+1):
        v=encoded&(B-1)
        if v>=B//2: v-=B
        encoded=(encoded-v)>>bits
        value+=v*(L//i)
    assert encoded==0
    return Q(value,L<<2*s)

def brute(k,m):
    r,s=2*m,k-m
    c=r+s
    n=2*c+2*s
    assert n<=8
    E=[(i,j) for i in range(c) for j in range(c,2*c)]
    for i in range(s):
        E.extend(((i,2*c+i),(c+i,2*c+s+i)))
    adj=[[] for _ in range(n)]
    for i,j in E:
        adj[i].append(j); adj[j].append(i)
    right=set(range(c,2*c))|set(range(2*c,2*c+s))
    totals=[0,0]
    for p in permutations(range(n)):
        order={v:i for i,v in enumerate(p)}
        a,b=0,0
        for v in range(n):
            if all(order[v]>order[j] for j in adj[v]):
                if v in right: b+=1
                else: a+=1
        if not b: totals[0]+=2**a
        if not a: totals[1]+=2**b
    return tuple(Q(x,factorial(n)) for x in totals)

def small_control():
    for k,m,known in [(1,0,Q(7,6)),(2,0,Q(277,210)),(2,1,Q(47,30))]:
        T=axis(k,m)
        assert brute(k,m)==(T,T)
        assert T==known
        print("k,m and exact axis:",k,m,T)

def inequalities():
    f=lambda u:(1-u*u/2)*(2*u-u*u/2)
    fp=lambda u:2-u-3*u*u+u**3
    g=lambda u:(u*(2-u))**2
    H=lambda u:8-18*u+12*u*u-3*u**3
    a,b=Q(149,200),Q(373,500)
    delta=Q(3,10**7)
    assert fp(a)>0>fp(b)
    assert a*H(b)/4 > Q(7,8000)>0
    assert Q(4)*b*(1-a)*(2-a)<1
    assert f(Q(3,4))-delta>Q(4,5)
    assert Q(99,10**5)*Q(7,8000)-Q(1,10**3)**2/(2*Q(991,1000))>delta
    print("Exact rational inequalities for positive rate gap passed.")

def sha(v):
    # A concise independent fingerprint without decimal conversion limits.
    a,b=v.numerator,v.denominator
    tobytes=lambda x:x.to_bytes((x.bit_length()+7)//8,'big')
    return hashlib.sha256(len(tobytes(a)).to_bytes(4,'big')+tobytes(a)+tobytes(b)).hexdigest()

if __name__=="__main__":
    inequalities()
    small_control()
    for k,m,expected in [(1000,1,1),(1500,1,-1)]:
        original,alt=axis(k,0),axis(k,m)
        ratio=alt/original
        assert (alt>original)-(alt<original)==expected
        if k==1500: assert Q(99966,100000)<ratio<Q(99967,100000)
        print(f"k={k}, m={m}, ratio={float(ratio):.12f}, original_SHA256={sha(original)}, alt_SHA256={sha(alt)}")
    print("PASS")
