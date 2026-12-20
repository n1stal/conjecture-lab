#!/usr/bin/env python3
"""Independent R2 geometric certificate. Standard Python >=3.8, exact arithmetic."""
from fractions import Fraction as F
from collections import Counter
from itertools import product
from math import gcd

def det(u,v): return u[0]*v[1]-u[1]*v[0]
def sub(u,v): return tuple(a-b for a,b in zip(u,v))

# Check the printed gauges as rational function identities, at a separating
# set of positive points. After cross multiplication and clearing the
# common p*q^2 denominator of the weights each side is a polynomial of
# degree <=3 in each variable (4 suffices). The 5x5 grid is unisolvent.
classes = [("1234 1240 1245 1250 5012",0),("1350 3501 5013 0123 0125 0124 0135",1),
           ("1402 1450 5014",2),("2340 2345 2402 2450 2501 4023 4024 4025 4501",3),
           ("3402 3450 0240 0245 0234 0250",4),("0140 0145",5)]
lookup={tuple(map(int,w)):i for words,i in classes for w in words.split()}
pairsH={(1,5),(5,1),(2,4),(4,2)}; pairsV={(0,2),(0,3),(0,4),(2,0),(3,0),(4,0)}
def house_words(E):
    language=[()]
    for depth in range(6):
        expanded=[]
        for old in language:
            for a in range(6):
                if old and det(E[old[-1]],E[a])<=0: continue
                if len(old)>=2 and old[-1] in (0,3) and (old[-2],a) not in pairsH:continue
                if len(old)>=2 and old[-1] in (1,5) and (old[-2],a) not in pairsV:continue
                if len(old)>=4 and det(E[old[-3]],E[old[-1]])==0 and old[-4]!=a:continue
                expanded.append(old+(a,))
        language=expanded
    return language
def symbolic():
    for p,q in product(map(F,range(1,6)),repeat=2):
        E=[(1,0),(0,1),(-q,1),(-1,0),(-p,-1),(0,-1)]
        M=[(p+q)/q**2,1,(p+q)/(p*q),1/q,(p+q)/q,p/q]
        W=house_words(E)
        assert len(W)==62 and set(lookup)==set(w[:4] for w in W)|set(w[2:] for w in W)
        for w in W:
            a,b,c=w[:3]
            assert M[lookup[w[2:]]]*abs(det(E[c],E[b]))==M[lookup[w[:4]]]*abs(det(E[a],E[b]))
    print("Hexhouse: 62 six-side transitions; 32 gauges; 25-point polynomial identity test")
    E=[(1,0),(1,1),(0,1),(-1,1),(-1,0),(-1,-1),(0,-1),(1,-1)]
    H=lambda i:i%4==0; D=lambda i:i%2!=0
    M=lambda a,b:2 if a%4==2 or H(a) and D(b) else 1
    n=0
    for a,b,c,d in product(range(8),repeat=4):
        if any(det(E[i],E[j])<=0 for i,j in [(a,b),(b,c),(c,d)]):continue
        if H(b) and (a+c)%8 or H(c) and (b+d)%8:continue
        assert M(c,d)*abs(det(E[c],E[b]))==M(a,b)*abs(det(E[a],E[b]))
        n+=1
    assert n==144
    print("Octagon: 144 mirror-admissible oriented quadruples")

# Direct phase-coordinate oracle. On each edge t ranges over (0,1), and is
# a two-dimensional affine form in the original chart (u,v), not gauge-normalized.
def geometry(P):
    m=len(P); E=[sub(P[(i+1)%m],P[i]) for i in range(m)]
    tab={}
    for i,j,k in product(range(m),repeat=3):
        if det(E[i],E[j])>0 and det(E[j],E[k])>0:
            den=det(E[k],E[j])
            tab.setdefault((i,j),[]).append((k,F(det(E[i],E[j]),den),F(det(sub(P[i],P[k]),E[j]),den)))
    return E,tab
U=(F(1),F(0),F(0));V=(F(0),F(1),F(0))
def axpy(A,B,C):return tuple(A*v+(B if i==2 else 0) for i,v in enumerate(C))
def val(r,z):return r[0]*z[0]+r[1]*z[1]+r[2]
def solve(C,D,box):
    A,B=sub(C,U),sub(D,V); h=det(A,B)
    if h:
        x=F(A[1]*B[2]-B[1]*A[2],h);y=F(B[0]*A[2]-A[0]*B[2],h)
        return (0,(x,y)) if all(lo<t<hi for (lo,hi),t in zip(box,(x,y))) else (-1,None)
    if any(R[0]==R[1]==0 and R[2]!=0 for R in (A,B)): return -1,None
    if not any(A+B):return 2,None
    # A,B parallel; rule out inconsistent equations or a line not intersecting the open rectangle.
    if any(A[i]*B[2]!=B[i]*A[2] for i in (0,1)):return -1,None
    R=next(r for r in (A,B) if r[0] or r[1])
    v=[val(R,z) for z in product(*box)]
    return (1,None) if min(v)<0<max(v) else (-1,None)
def spectrum(P):
    E,tab=geometry(P);m=len(P); T=84; div=[j for j in range(1,T+1) if T%j==0]
    exceptional=set(); regular=Counter(); nverts=0
    for i,j in product(range(m),repeat=2):
        if det(E[i],E[j])<=0:continue
        nodes=[((F(0),F(1)),(F(0),F(1)),[(i,j,U,V)])]
        for n in range(1,T+1):
            new=[]
            for x,y,hist in nodes:
                a,b,A,B=hist[-1];axis=0 if A[0] else 1;L,H=(x,y)[axis];pieces=[]
                for c,k,t in tab[a,b]:
                    C=axpy(k,t,A);r=C[axis];lo,hi=sorted((-C[2]/r,(1-C[2])/r))
                    l,h=max(L,lo),min(H,hi)
                    if l>=h:continue
                    box=[x,y];box[axis]=l,h
                    pieces.append((l,h))
                    new.append((*box,hist+[(b,c,B,C)]))
                pieces.sort();assert pieces[0][0]==L and pieces[-1][1]==H and all(s[1]==t[0] for s,t in zip(pieces,pieces[1:]))
            nodes=new
        for x,y,hist in nodes:
            nverts+=1;assert hist[T]==(i,j,U,V)
            generic=min(n for n in div if hist[n]==(i,j,U,V))
            regular[generic]+=1
            for n in div:
                a,b,A,B=hist[n]
                if (a,b)!=(i,j):continue
                dim,z=solve(A,B,(x,y));assert dim!=1
                if dim!=0:continue
                period=min(k for k in div if hist[k][:2]==(i,j) and (val(hist[k][2],z),val(hist[k][3],z))==z)
                if period!=generic:exceptional.add((period,i,j,*z))
    assert set(regular)=={4,12,28}
    assert Counter(n for n,*_ in exceptional)=={7:7}
    assert (7,0,1,F(3,4),F(1,3)) in exceptional
    print("T^84 identity on every real regular phase point;",nverts,"terminal rectangles;",dict(sorted(regular.items())))
    print("Seven isolated points of period 7; sample:",sorted(exceptional)[0])
    return exceptional
# Symbolic negative control: each coordinate of a vertex is a linear form a*N+b.
# It suffices to check affine recurrences at two values of N since the primitive
# tangent vectors are N-independent. Signs/interiority for all N follow from
# the slopes of the slacks and their values at N=3.
def perturbation():
    coords=[];muls=[];slacks=[]
    for N in (3,6,9):
        P=[(N,0),(5*N-1,0),(6*N,N+1),(6*N,7*N),(4*N,9*N),(2*N,9*N),(0,7*N),(0,N)]
        E=[sub(P[(i+1)%8],P[i]) for i in range(8)]
        L=[gcd(abs(a),abs(b)) for a,b in E];E=[(a//l,b//l) for (a,b),l in zip(E,L)]
        ids=[0,1,2,3,5,6]*2
        t=[F(2*N,3),N+F(2,3)];J=[F(1),F(1)]
        for a,b,c in zip(ids,ids[1:],ids[2:]):
            den=det(E[c],E[b]);k=F(det(E[a],E[b]),den)
            d=F(det(sub(P[a],P[c]),E[b]),den)
            t.append(k*t[-2]+d);J.append(k*J[-2])
        assert t[:6]==t[6:12] and J[6:8]==[F(-1,2),-2]
        assert max(abs(j) for j in J[:6:2])<=2
        marg=[y for i,v in zip(ids,t[:6]) for y in (v,L[i]-v)]
        assert min(marg)>=F(1,3)
        coords.append(t);muls.append(J);slacks.append(marg)
    assert muls[0]==muls[1]==muls[2]
    assert all(0<=b-a==c-b for a,b,c in zip(*slacks))
    print("Negative control: affine-in-N six-cycle, every slack >=1/3 for N>=3; six-step derivative (-1/2,-2).")
if __name__=="__main__":
    symbolic()
    spectrum([(0,0),(6,0),(6,6),(3,9),(1,9),(0,6)])
    perturbation()
