#!/usr/bin/env python3
"""Exact subtree enumerator for arbitrary simple graphs; Python 3, stdlib only."""
from collections import defaultdict
from itertools import combinations
from fractions import Fraction


def norm(v):
    # Zero is absent; equal positive labels are in the same forest component.
    names = {0: 0}
    return tuple(names.setdefault(x, len(names)) for x in v)


def add(tab, key, c, s):
    a, b = tab.get(key, (0, 0))
    tab[key] = (a+c, b+s)


def moments(n, E):
    E = {(min(a,b), max(a,b)) for a,b in E}
    assert all(0 <= a < b < n for a,b in E)
    past = [[a for a in range(b) if (a,b) in E] for b in range(n)]
    last = [max([a]+[b for x,b in E if x==a]) for a in range(n)]
    bag = []
    dp = {((), False): (1, 0)}
    for t in range(n):
        bag.append(t)
        nd = {}
        for (v, closed), (c,s) in dp.items():
            add(nd,(v+(0,),closed),c,s)
            if not closed: add(nd,(v+(max(v,default=0)+1,),False),c,s+c)
        dp = nd
        for a in past[t]:
            i = bag.index(a)
            nd = dict(dp)                 # omit this edge
            for (v,closed),(c,s) in dp.items():
                x,y = v[i],v[-1]
                if x and y and x!=y:      # include unless absent or cyclic
                    w = norm(x if z==y else z for z in v)
                    add(nd,(w,closed),c,s)
            dp = nd
        keep = [i for i,a in enumerate(bag) if last[a]>t]
        nd = {}
        for (v,closed),(c,s) in dp.items():
            w = tuple(v[i] for i in keep)
            gone = (set(v)-{0}) - set(w)
            if gone and (closed or len(gone)!=1 or any(w)): continue
            add(nd,(norm(w),closed or bool(gone)),c,s)
        dp = nd
        bag = [bag[i] for i in keep]
    return dp.get(((),True),(0,0))


def brute(n,E):
    # Direct edge-set loop, independent of the frontier algorithm.
    E = list(E)
    c, s = n, n                    # singleton subtrees
    for m in range(1,1<<len(E)):
        adj = defaultdict(list)
        for i,(a,b) in enumerate(E):
            if (m>>i)&1:
                adj[a].append(b); adj[b].append(a)
        if len(adj)!=m.bit_count()+1: continue
        seen=set(); queue=[next(iter(adj))]
        while queue:
            u=queue.pop()
            if u not in seen:
                seen.add(u); queue.extend(adj[u])
        if len(seen)==len(adj): c+=1; s+=len(adj)
    return c,s


def run(n):
    E={(a,b) for a,b in combinations(range(n),2) if min(b-a,n-b+a)<=2}
    N,S=moments(n,E); print(f'n={n} N={N} S={S}')
    rows=[]
    for d in range(1,n//2+1):
        H= E ^ {(0,d)}
        C,T=moments(n,H)
        D=N*T-S*C
        print(d,C,T,D)
        rows.append((d,C,T,D))
    return N,S,rows


def main():
    all4=list(combinations(range(4),2))
    for mask in range(1<<len(all4)):
        E=[e for i,e in enumerate(all4) if mask>>i&1]
        assert moments(4,E)==brute(4,E)
    # Complete graph count by Cayley's formula agrees with graph-independent DP.
    from math import comb
    for n in range(1,8):
        by_order=[n]+[comb(n,k)*k**(k-2) for k in range(2,n+1)]
        assert moments(n,list(combinations(range(n),2))) == (
            sum(by_order),sum((j+1)*v for j,v in enumerate(by_order)))
    n21,s21,control=run(21)
    assert control[2][-1]==12352752852138720
    N,S,rows=run(22)
    assert (N,S)==(40370596618,815417356732)
    assert all(r[-1]<0 for r in rows)
    # Closest addition to neutrality; use actual rational mean difference.
    closest=max(rows[2:],key=lambda r: Fraction(r[2],r[1]))
    gap=Fraction(S,N)-Fraction(closest[2],closest[1])
    print("closest addition d =",closest[0],"; mean decreases by",gap)
    kn=[22]+[comb(22,k)*k**(k-2) for k in range(2,23)]
    assert Fraction(sum((k+1)*v for k,v in enumerate(kn)),sum(kn)) > Fraction(S,N)
    print("PASS: all 64 labelled graphs on four vertices, K1..K7, control C21^2, 11 strict inequalities C22^2, K22 comparison.")

if __name__=="__main__": main()
