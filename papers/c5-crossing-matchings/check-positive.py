#!/usr/bin/env python3
"""Independent exact check of the C5 geometric forcing table."""
from itertools import product, permutations, combinations
from functools import lru_cache
from pathlib import Path
from collections import Counter

CX = (((0,0),(6,0),(6,6),(0,6)), ((0,0),(6,0),(0,6),(2,2)))

def orient(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])

def sgn(x):
    assert x
    return 1 if x > 0 else -1

def norm(row, i):
    return tuple(x * row[0 if i else 1] for x in row)

def templates(typ):
    if typ == 0:
        orders = tuple(tuple((i + t) % 4 for t in (1,2,3)) for i in range(4))
    else:
        orders = ((1,3,2), (2,3,0), (0,3,1))
    vals = []
    for i, order in enumerate(orders):
        local = []
        for cut in (1,2,3):
            row = [0] * 4
            for k, j in enumerate(order):
                row[j] = 1 if k < cut else -1
            local.append(norm(row,i))
        vals.append(tuple(local))
    if typ:
        vals.append(((1,1,-1,0),(1,-1,1,0),(1,-1,-1,0)))
    return {sum(x, ()) for x in product(*vals)}

def avoiders():
    result = set()
    for a,b in product((1,2),repeat=2):
        Q=(a,b,a,b)
        S=[]
        for i,k in enumerate(Q):
            row=[0]*4
            for j in (1,2,3):
                row[(i+j)%4]=1 if j<=k else -1
            S.extend(norm(row,i))
        result.add(tuple(S))
    return result

@lru_cache(None)
def direction(typ,i,row):
    X=CX[typ]
    for x,y in product(range(-7,8), repeat=2):
        a,b=X[i]
        dets={j:orient(X[i],(a+x,b+y),X[j]) for j in range(4) if j!=i}
        if all(z and sgn(z)==row[j] for j,z in dets.items()):
            return x,y
    raise AssertionError((typ,i,row))

def valid_geometry(typ,S,C,E):
    X=CX[typ]; D=10_000; Q=[]
    for i in range(4):
        x,y=X[i]; u,v=direction(typ,i,S[4*i:4*i+4])
        for r in range(1,C.count(i)+1):
            Q.append((D*D*x+D*r*u-r*r*v,D*D*y+D*r*v+r*r*u))
    # Independently validate the homogeneous signature, without using it to test crossing.
    for a,b,c in combinations(range(10),3):
        A,B,C1=C[a],C[b],C[c]
        obs=sgn(orient(Q[a],Q[b],Q[c]))
        if len({A,B,C1})==3:
            assert obs==sgn(orient(X[A],X[B],X[C1]))
        elif A==B!=C1:
            assert obs==S[4*A+C1]
        elif A!=B==C1:
            assert obs==S[4*B+A]
    deg=[0]*5
    for i,j in combinations(range(5),2):
        a,b=map(Q.__getitem__,E[i]); c,d=map(Q.__getitem__,E[j])
        if orient(a,b,c)*orient(a,b,d)<0 and orient(c,d,a)*orient(c,d,b)<0:
            deg[i]+=1;deg[j]+=1
    return deg==[2]*5

def test_record(t,S,C,E):
    assert t in (0,1) and len(S)==16 and len(C)==10 and len(E)==5
    assert tuple(sorted(C))==C and all(0<=c<4 for c in C)
    assert sorted(x for e in E for x in e)==list(range(10))
    assert all(C[a]!=C[b] for a,b in E)
    assert S in templates(t)
    return valid_geometry(t,S,C,E)

def symmetry(typ):
    if typ:
        return [p+(3,) for p in permutations(range(3))]
    return [tuple((a+e*i)%4 for i in range(4)) for a,e in product(range(4),(-1,1))]

def permute_sign(typ,S,p):
    X=CX[typ]
    d=sgn(orient(X[p[0]],X[p[1]],X[p[2]]))
    rows=[[0]*4 for _ in range(4)]
    for i,j in product(range(4),repeat=2):
        rows[p[i]][p[j]]=d*S[4*i+j]
    return sum((norm(row,i) for i,row in enumerate(rows)),())

def signkey(typ,S):
    return min(permute_sign(typ,S,p) for p in symmetry(typ))

def read():
    out=[]
    for row in Path(__file__).with_name("positive-witnesses.txt").read_text().splitlines():
        D=tuple(map(int,row.split())); assert len(D)==37
        t=D[0]; S=D[1:17]; C=D[17:27]; E=tuple(zip(D[27:37:2],D[28:37:2]))
        assert test_record(t,S,C,E)
        out.append((t,S,C,E))
    return out

if __name__=="__main__":
    records=read()
    assert len(records)==158
    for typ in (0,1):
        T=templates(typ); assert len(T)==81
        pos={S for t,S,C,E in records if t==typ}
        assert len(pos)==(77 if typ==0 else 81)
        assert T-pos==(avoiders() if typ==0 else set())
        assert {signkey(typ,S) for S in T-pos}.isdisjoint(signkey(typ,S) for S in pos)
        # Compact covering by four-colour symmetry and reuse of identical crossing witnesses.
        orbits={signkey(typ,S) for S in pos}
        masks={}
        for C,E in sorted({(C,E) for t,S,C,E in records if t==typ}):
            covers={signkey(typ,S) for S in pos if valid_geometry(typ,S,C,E)}
            masks[C,E]=covers
        unclaimed=set(orbits)
        picked=[]
        while unclaimed:
            w=max(masks, key=lambda x:len(unclaimed&masks[x]))
            hit=unclaimed&masks[w]
            assert hit
            picked.append((w,sorted(hit)));unclaimed-=hit
        print("type",typ,"templates",len(T),"verified",len(pos),"positive orbits",len(orbits),"certificates",len(picked))
        for (C,E),orb in picked:
            print("  "+"".join(map(str,C)),",".join(str(a)+str(b) for a,b in E),
                  " / ".join("".join("-" if a<0 else "+" if a>0 else "." for a in S) for S in orb))
    # False transcript rejected: the first certificate is not a five-cycle after changing two ends.
    t,S,C,E=records[0]
    assert any(not test_record(t,S,C,E[:i]+((E[i][0],E[j][1]),)+E[i+1:j]+((E[j][0],E[i][1]),)+E[j+1:])
               for i,j in combinations(range(5),2)
               if C[E[i][0]]!=C[E[j][1]] and C[E[j][0]]!=C[E[i][1]])
    print("mutated positive certificate rejected")

