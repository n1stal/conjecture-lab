#!/usr/bin/env python3
"""Exact, standard-library-only replay. No solver, external network, or floating point."""
from pathlib import Path
from itertools import product
from fractions import Fraction as F
import json
d=json.loads((Path(__file__).parent/"data.json").read_text())
r,A,B=d["vec"],d["A"],d["B"]
# Functional from the note, independently transcribed, row-major; + = +1,- = -1.
wt=[
[0,1,0,-1,-1,0,0,0,-1,0],[-1,0,1,0,0,0,0,0,0,-1],
[0,0,0,1,0,0,-1,0,0,-1],[-1,0,0,0,0,0,-1,-1,-1,-1],
[0,0,0,-1,0,-1,0,-1,0,-1],[0,0,-1,0,0,1,0,0,-1,-1],
[-1,-1,-1,-1,0,0,0,0,0,-1],[0,0,-1,0,-1,0,-1,0,0,-1],
[-1,0,0,0,-1,0,0,1,0,-1],[-1,-1,0,0,-1,0,-1,0,-1,1]]
dot=lambda x,y:sum(a*b for a,b in zip(x,y))
W=sum(wt,[])
edges={tuple(sorted((A[i],B[j]))) for i,j in product(range(10),repeat=2) if wt[i][j]<0}
assert len(edges)==36 and edges=={tuple(e) for e in d["g"]}
assert {A[i] for i,j in product(range(10),repeat=2) if wt[i][j]==1 and A[i]==B[j]}==set(A)&set(B)==set(d["S"])
assert len([w for w in W if w==1])==6 and {w for w in W}=={-1,0,1}
def extends(colors):
    if len(colors)==14:return True
    choices=[]
    for u in set(range(14))-set(colors):
        forbidden={colors[v] for v in colors if tuple(sorted((u,v))) in edges}
        legal=sorted(set(range(4))-forbidden)
        choices.append((len(legal),u,legal))
    _,u,legal=min(choices)
    return any(extends({**colors,u:k}) for k in legal)
anchors=[0,2,8,13]
assert all(tuple(sorted((x,y))) in edges for x in anchors for y in anchors if x!=y)
assert not extends(dict(zip(anchors,range(4))))
print("classical: no score 6")
def strategy(x,y):return [int(a==b) for a in x for b in y]
def rankmod(rows,p):
    piv={}
    for row in rows:
        y=[x%p for x in row]
        for j in range(len(y)):
            yj=y[j]
            if not yj:continue
            if j not in piv:
                piv[j]=[(k*pow(yj,-1,p))%p for k in y];break
            y=[(v-yj*w)%p for v,w in zip(y,piv[j])]
    return len(piv)
R=[]
for a,b in d["worlds"]:
    assert len(a)==len(b)==10 and all(x in range(4) for x in a+b)
    row=strategy(a,b)
    assert dot(W,row)==5
    R.append([1]+row)
assert rankmod(R,1009)==100
print("facet: 100 independent augmented rows mod 1009, all score 5")
def basis(v):
    a,b,c,d=v
    return [v,[-b,a,d,-c],[-c,-d,a,b],[-d,c,-b,a]]
probs=[]
for i,j in product(range(10),repeat=2):
    x,y=r[A[i]],r[B[j]]
    U,V=basis(x),basis(y)
    for Z,z in [(U,x),(V,y)]:
        assert all(dot(a,b)==(dot(z,z) if u==v else 0) for u,a in enumerate(Z) for v,b in enumerate(Z))
    P=[[F(dot(a,b)**2,4*dot(x,x)*dot(y,y)) for b in V] for a in U]
    assert all(sum(row)==F(1,4) for row in P) and all(sum(row)==F(1,4) for row in zip(*P))
    probs.append(sum(P[c][c] for c in range(4)))
assert dot(W,probs)==6
print("quantum: exact rational probabilities, uniform marginals, score 6; NS=S=6")
