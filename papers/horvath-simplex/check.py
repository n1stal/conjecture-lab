"""Reproduce the volume/optimization checks; requires numpy and scipy, no network."""
from fractions import Fraction
from itertools import product
from math import isqrt
from random import Random
from scipy.spatial import ConvexHull
import numpy as np

def bareiss(matrix):
    a=[list(map(int,row)) for row in matrix]; n=len(a); den=sgn=1
    for i in range(n-1):
        p=next((k for k in range(i,n) if a[k][i]),None)
        if p is None: return 0
        if p!=i: a[i],a[p]=a[p],a[i]; sgn=-sgn
        for j in range(i+1,n):
            for k in range(i+1,n):
                num=a[j][k]*a[i][i]-a[j][i]*a[i][k]
                assert num%den==0
                a[j][k]=num//den
        den=a[i][i]
    return sgn*a[-1][-1]

def hull(u,scale):
    N=len(u); n=N-1; norm=sum(x*x for x in u); m=min(u)
    # First n barycentric coordinates, scaled by N*||u||^2; subtract
    # the scaled interior simplex centroid. Compare with the standard
    # coordinate simplex in the same chart (ordinary volume 1/n!).
    pts=set()
    for i in range(N):
        for c in (0,scale):
            pts.add(tuple(N*(norm*int(i==j)-c*(u[i]-m)*u[j])-norm
                          for j in range(n)))
    pts=sorted(pts)
    # Qhull supplies a triangulation only; every resulting facet-apex
    # determinant and the volume comparison below is exact rational arithmetic.
    facets=ConvexHull(np.asarray(pts,dtype=float)).simplices
    dets=sum(abs(bareiss([pts[j] for j in f])) for f in facets)
    return Fraction(dets,(N*norm)**n)

def hull_checks():
    rng=Random(599023); pairs=facetsignmutants=0
    for n in range(2,8):
        while_set={tuple([-n]+[1]*n),tuple([-1]*n+[n]),tuple([-1,1]+[0]*(n-1))}
        while len(while_set)<18:
            u=[rng.randint(-5,5) for _ in range(n)];u+=[-sum(u)]
            if max(u)>0: while_set.add(tuple(u))
        for u in sorted(while_set):
            norm=sum(x*x for x in u)
            v=Fraction(sum((-x)*(-x-n*min(u)) for x in u if x<0),norm)
            w=Fraction(sum((-x)*(x-n*min(u)) for x in u if x<0),norm)
            assert hull(u,1)==v
            assert hull(u,2)==2*v
            assert w!=v
            pairs+=1;facetsignmutants+=1
    print('exact ratios from independent facet determinants:',2*pairs,
          '; wrong-sign controls rejected:',facetsignmutants)

def delta(n,l):
    N=n+1
    def q(x):return N*(x-1)**2+n*n*x*(n-x)
    d=q(l)-q(l+1)-N
    if d<0:return 1
    z=4*N*q(l+1)-d*d
    return (z>0)-(z<0)

def sign_checks():
    comparisons=0;badfloor=0
    for n in range(3,25001):
        x=isqrt(n+3); L=(n+x+int(x*x<n+3)+1)//2
        for l in (range(1,n) if n<=350 else sorted({1,L-1,min(L,n-1),n-1})):
            if not 1<=l<n:continue
            val=delta(n,l)
            assert val==(1 if l<L else -1)
            comparisons+=1
        floor=(n+x)//2
        if floor<L and delta(n,floor)==1: badfloor+=1
    print('exact adjacent comparisons:',comparisons,'; false floor rejected:',badfloor)
if __name__=='__main__':hull_checks();sign_checks()
