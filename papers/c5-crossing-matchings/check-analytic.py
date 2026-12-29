#!/usr/bin/env python3
"""Exact arithmetic sanity checks of the computer-free local constructions."""
from itertools import combinations

def ori(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])

def cross(e,f):
    a,b=e;c,d=f
    return ori(a,b,c)*ori(a,b,d)<0 and ori(c,d,a)*ori(c,d,b)<0

def strand(X,v,t,D):
    x,y=X;u,w=v
    return (D*D*x+D*t*u-t*t*w, D*D*y+D*t*w+t*t*u)

T=((0,0),(6,0),(0,6)); A=(1,-1);C=(-1,0)
E=((0,0,2,1),(0,2,2,3),(0,3,2,0),(0,1,1,0),(1,1,2,2))
want={(0,1),(0,4),(1,3),(2,3),(2,4)}
for B in [(1,1),(2,-1)]:
    P=[[strand(X,v,t+1,1000) for t in range(m)] for X,v,m in zip(T,(A,B,C),(4,2,4))]
    e=[(P[x][i],P[y][j]) for x,i,y,j in E]
    assert {ij for ij in combinations(range(5),2) if cross(e[ij[0]],e[ij[1]])}==want
    if B==(1,1):
        # Swapping the two ranks in the third class must add exactly one crossing.
        P[1].reverse()
        e=[(P[x][i],P[y][j]) for x,i,y,j in E]
        assert {ij for ij in combinations(range(5),2) if cross(e[ij[0]],e[ij[1]])}==want|{(3,4)}

X=((0,0),(1,0),(1,1),(0,1)); V=((2,1),(-1,2),(-2,-1),(1,-2))
trips=checks=0
for n in range(4,29):
    P=[strand(X[i%4],V[i%4],i//4+1,10000*n) for i in range(n)]
    for a,b,c in combinations(range(n),3):
        assert ori(P[a],P[b],P[c]);trips+=1
    E=[(a,b) if a%4<b%4 else (b,a) for a,b in combinations(range(n),2) if a%4!=b%4]
    for e,f in combinations(E,2):
        a,b=e;c,d=f
        if len(set(e+f))!=4:continue
        A={a%4,b%4}; B={c%4,d%4}
        if A==B:
            i,j=sorted(A); diagonal=(j-i==2)
            predicted=(((a<c)==(b<d)) == diagonal)
        elif not A&B:
            predicted={frozenset(A),frozenset(B)}=={frozenset((0,2)),frozenset((1,3))}
        else:
            shared=(A&B).pop();other=(A-{shared}).pop();other2=(B-{shared}).pop()
            if other==(shared+2)%4 and other2==(shared+3)%4:
                predicted=(a if a%4==shared else b)<(c if c%4==shared else d)
            elif other2==(shared+2)%4 and other==(shared+3)%4:
                predicted=(c if c%4==shared else d)<(a if a%4==shared else b)
            else:predicted=False
        assert cross((P[a],P[b]),(P[c],P[d]))==predicted
        checks+=1
print("Local C5 witnesses for two sign cases, and a rejected rank swap: PASS.")
print(f"Four-strand constructions: {trips:,} exact noncollinearity checks, {checks:,} exact independent edge-pair checks: PASS.")

