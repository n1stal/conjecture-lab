#!/usr/bin/env python3
"""AKL Question 9 stress tests. Python 3.8+, no external packages.
Finite verification supplements the general proof; it does not establish it."""
from collections import Counter
from fractions import Fraction
from random import Random
from itertools import product, combinations
from math import isqrt

def hc():
    rng=Random(20261228)
    total=mutants=0
    for n in range(2,9):
        for _ in range(24):
            vertices=range(n)
            edges={e for e in combinations(vertices,2) if rng.randrange(4)==0}
            for e in rng.sample(sorted(set(combinations(vertices,2))-edges),
                                min(6,n*(n-1)//2-len(edges))):
                i,j=e; h=(1<<i)|(1<<j)
                ne={i,j}
                for a,b in edges:
                    if a in e or b in e: ne.update([a,b])
                t=n+1; om=[(1<<a)|(1<<b) for a,b in edges]
                z=p=0
                for mask in range(1<<n):
                    if any(mask&ab==ab for ab in om): continue
                    m=t**(n-bin(mask).count('1'))
                    z+=m
                    if mask&h==h: p+=m
                assert Fraction(p,z)>=Fraction(t**(len(ne)-2),(1+t)**len(ne))
                if Fraction(p,z)<Fraction(1,(1+t)**2): mutants+=1
                edges.add(e) # exactly condition both ends not retained
                total+=1
    assert mutants
    print("Hard-core sequential exact pair bounds:",total,"; overoptimistic free-site control rejected:",mutants)

def cyc(n):
    return tuple(range(n)),lambda x,y:(x+y)%n,lambda x,y:(x-y)%n,0
def rectangle(a,b):
    G=tuple(product(range(a),range(b)))
    return G,lambda x,y:((x[0]+y[0])%a,(x[1]+y[1])%b),lambda x,y:((x[0]-y[0])%a,(x[1]-y[1])%b),(0,0)
def diff(S,sub): return {sub(x,y) for x in S for y in S}
def period(S,plus,sub):
    x=next(iter(S)); return {sub(y,x) for y in S if {plus(z,sub(y,x)) for z in S}==S}
def prune(S,H,plus,sub,zero,sym=None):
    if sym is not None: S=S|{sub(sym,x) for x in S}
    for x in sorted(S):
        if x not in S: continue
        orbit={x,sub(sym,x)} if sym is not None else {x}
        if sym is not None and zero in orbit: continue
        if diff(S-orbit,sub)==H: S=S-orbit
    if sym is None:
        x=min(S); S={sub(y,x) for y in S}
    assert zero in S and diff(S,sub)==H
    assert len(period(S,plus,sub))<=(4 if sym is not None else 2)
    if sym is not None: assert S=={sub(sym,x) for x in S}
    return S
def close(S,D,sub,zero):
    assert zero in S
    for x in sorted(D-S):
        if all(sub(x,a) in D for a in S): S=S|{x}
    assert diff(S,sub)==D
    assert all(any(sub(x,a) not in D for a in S) for x in D-S)
    return S
def intbasis(h):
    b=isqrt(h) or 1
    # Using floor rather than ceil here is also valid.
    return set(range(b))|set(range(0,h+1,b))|{h}
def cyclic_fixtures():
    nchecks=0
    for n in list(range(2000,2100))+[2401,8191,65521]:
        k=isqrt(isqrt(n))
        if k**4<n:k+=1
        k+=2; h=k*k
        assert n>12*h
        S=set(range(k))|set(range(0,h+1,k)); A=S|{4*h}
        sub=lambda a,b:(a-b)%n
        D=diff(A,sub)
        assert len(S)==2*k and len(A)==2*k+1
        assert diff(S,sub)=={x%n for x in range(-h,h+1)}
        assert close(set(A),D,sub,0)==A and (h+1-len(S))*(h+1)>n
        assert len(close(set(S),diff(S,sub),sub,0))>len(S) # no rogue: not solid
        nchecks+=1
    print("Cyclic solid obstructions and rogue-deletion controls:",nchecks)
def subgroup_fixtures():
    tests=strong=0
    for typ,h,q in product(['split','nonsplit'],[17,36,49,63,80,100],[2,3,4,7]):
        if typ=='split':
            G,plus,sub,z=rectangle(h,q)
            H={(v,0) for v in range(h)}; U={(v,0) for v in intbasis(h-1)}; y=(1,1)
        else:
            G,plus,sub,z=cyc(h*q)
            H=set(range(0,len(G),q)); U={q*v for v in intbasis(h-1)}; y=1
        U=prune(U,H,plus,sub,z,plus(y,y) if q==2 else None)
        A=U|{y}; D=diff(A,sub); B=close(A,D,sub,z)
        assert B&H==U and len(B-H)<=4 and H<=D
        if (h-len(U))*h>len(B-H)*len(G):strong+=1
        tests+=1
    print("Split/nonsplit subgroup completions checked:",tests,"; packing gap positive:",strong)
def jump_fixtures():
    tests=strong=0
    for h,t,q in [(16,4,431),(64,4,431),(81,5,503),(100,7,709),(121,8,809)]:
        G,plus,sub,z=rectangle(h,q); H={(a,0) for a in range(h)}
        U=prune({(a,0) for a in intbasis(h-1)},H,plus,sub,z)
        V=intbasis(t-1); S={(a,b) for a,_ in U for b in V}
        P={(a,b) for a in range(h) for b in range(t)}
        assert diff(S,sub)=={(a,b%q) for a in range(h) for b in range(1-t,t)}
        assert period(U,plus,sub)==period(S,plus,sub)
        A=S|{(0,4*t)}; B=close(A,diff(A,sub),sub,z)
        assert B&P==S and len(B-P)<=2
        if (len(P)-len(S))*len(P)>len(B-P)*len(G):strong+=1
        tests+=1
    print("Strip completions / positive packing gaps:",tests,strong)
def direct():
    n=12; A={0,1,5,6}; sub=lambda x,y:(x-y)%n
    D=diff(A,sub); assert close(A,D,sub,0)==A
    hist=Counter()
    for mask in range(1,1<<n):
        W={j for j in range(n) if mask>>j&1}; E=diff(W,sub)
        if D&E=={0}: hist[len({(a+e)%n for a in A for e in E})]+=1
    assert hist=={4:12,10:12,11:12}
    print("Z/12: all 4095 nonempty W; admissible-by-coverage:",sorted(hist.items()))
if __name__=="__main__":
    hc();cyclic_fixtures();subgroup_fixtures();jump_fixtures();direct()
    print("PASS")

