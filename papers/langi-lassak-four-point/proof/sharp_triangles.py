"""Stand-alone, exact proof of the hexagon's sharp four-point packing value.
Python 3 standard library only. Closed triangles include all interior/boundary points.
"""
from functools import lru_cache
from fractions import Fraction as Q
from itertools import combinations,combinations_with_replacement,product
from math import gcd

P=((-8,0),(0,-1),(8,0),(5,4),(0,8),(-5,4)); F=(0,1); center=(0,Q(32,13)); t=Q(16,13)
sub=lambda a,b:(a[0]-b[0],a[1]-b[1])
cross=lambda a,b:a[0]*b[1]-a[1]*b[0]
dot=lambda a,b:a[0]*b[0]+a[1]*b[1]
def hull(X):
    def chain(X):
        L=[]
        for p in X:
            while len(L)>1 and cross(sub(L[-1],L[-2]),sub(p,L[-1]))<=0:L.pop()
            L.append(p)
        return L[:-1]
    X=sorted(set(X));return chain(X)+chain(reversed(X))
def faces(H):
    for p,q in zip(H,H[1:]+H[:1]):
        x,y=sub(q,p);g=gcd(x,y);n=(y//g,-x//g);yield n,dot(n,p)

assert hull(P)==list(P)
assert all(dot(n,F)<h and dot(n,center)<=h for n,h in faces(list(P)))
# d(p,q) = max 2 n.(p-q)/h over difference-body support facets n.z <= h.
fac=list(faces(hull(sub(p,q) for p,q in product(P,repeat=2))))
N=[n for n,h in fac];dist=lambda p,q:max(2*Q(dot(n,sub(p,q)),h) for n,h in fac)
assert len(N)==12 and max(dist(center,q) for q in P)==t
assert sorted(dist(a,b) for a,b in combinations([P[0],P[2],P[4],center],2))==[t]*3+[2]*3
assert (1+t)**2<5

D=2**3; sc=lambda p:tuple(D*x for x in p)
children={};extrema={};labels={}
def install(i,V):
    extrema[i]=[(min(dot(n,v) for v in V),max(dot(n,v) for v in V)) for n in N]
    labels[i]=V
for j,p in enumerate(P):install(j+1,(sc(p),sc(P[(j+1)%6]),sc(F)))
root=tuple(range(1,7))
# Tuples label triangles via (parent, child) encoded in base 8; variable root disjoint from descendants.
def split(i):
    if i not in children:
        a,b,c=labels[i]
        def mid(x,y):
            assert all((u+v)%2==0 for u,v in zip(x,y))
            return tuple((u+v)//2 for u,v in zip(x,y))
        d,e,f=mid(a,b),mid(b,c),mid(c,a)
        children[i]=tuple(8*i+k for k in range(4))
        for ident,V in zip(children[i],[(a,d,f),(d,b,e),(f,e,c),(f,d,e)]):install(ident,V)
    return children[i]

@lru_cache(None)
def possible(i,j,strict):
    # Max of n.(p-q) over two closed triangles is max_Ti n.p - min_Tj n.q.
    r=[]
    for k,(n,h) in enumerate(fac):
        lhs=2*t.denominator*(extrema[i][k][1]-extrema[j][k][0]); rhs=D*t.numerator*h
        if lhs>rhs or (not strict and lhs==rhs):r.append(k)
    return tuple(r)
@lru_cache(None)
def common_open_halfplane(a,b,c):
    a,b,c=N[a],N[b],N[c];z=(cross(a,b),cross(b,c),cross(c,a))
    if z==(0,0,0):return dot(a,b)>0 and dot(b,c)>0
    # det(b,c)*a + det(c,a)*b + det(a,b)*c = 0. Mixed signs iff no nonzero nonnegative relation.
    return min(z)<0<max(z)
# Cross-check all 12^3 decisions directly against rational rays inside each angular sector.
rays=[(y,-x) for x,y in N];U={(a[0]+b[0],a[1]+b[1]) for a in rays for b in rays}
for i,j,k in product(range(len(N)),repeat=3):
    assert common_open_halfplane(i,j,k)==any(all(dot(N[v],u)>0 for v in (i,j,k)) for u in U)
def survives(C,strict):
    if any(not possible(a,b,strict) for a,b in combinations(C,2)):return False
    if not strict:return True
    # If all three p-to-q witnesses beat t, then all three satisfy n.(p-center)>0.
    for j,i in enumerate(C):
        lists=[possible(i,k,True) for l,k in enumerate(C) if l!=j]
        if not any(common_open_halfplane(*A) for A in product(*lists)):return False
    return True
def run(strict):
    cur=[C for C in combinations_with_replacement(root,4) if survives(C,strict)]
    counts=[len(cur)]
    for depth in range(3):
        cur=[D for C in cur for D in product(*(split(i) for i in C))
             if D[0]<=D[1]<=D[2]<=D[3] and survives(D,strict)]
        counts.append(len(cur))
    return counts

print('sharp strict survivors:',x:=run(True));assert x[-1]==0
print('non-strict positive-control survivors (no open-halfplane prune):',x:=run(False));assert x[-1]>0
print('PASS: closed-domain D4=16/13; six witness distances [16/13]*3+[2]*3')
