"""Finite diagnostics for the directed-path clique-transversal reduction.
Standard library only. Exact enumeration; no inputs.
"""
from itertools import product
from random import Random
from collections import Counter


def maximal_cliques(adj):
    out = []
    def bk(R, P, X):
        if not P and not X:
            out.append(R)
            return
        ux = P | X
        u = max((i for i in range(len(adj)) if ux >> i & 1), key=lambda i: (P & adj[i]).bit_count())
        cand = P & ~adj[u]
        while cand:
            b = cand & -cand
            v = b.bit_length()-1
            bk(R | b, P & adj[v], X & adj[v])
            P ^= b
            X |= b
            cand ^= b
    bk(0, (1<<len(adj))-1, 0)
    return sorted(out)


def min_transversals(cliques):
    # Independent generic hitting-set branching. A currently redundant chosen
    # vertex can never acquire a private hyperedge by adding more vertices.
    seen, ans = set(), set()
    def visit(s):
        if s in seen: return
        seen.add(s)
        private = 0
        for c in cliques:
            t = c & s
            if t and t.bit_count()==1: private |= t
        if private != s: return
        missed = [c for c in cliques if c & s == 0]
        if not missed:
            ans.add(s)
            return
        c = min(missed, key=int.bit_count)
        while c:
            b = c & -c
            c ^= b
            visit(s | b)
    visit(0)
    return ans


def source_opt(n, E):
    neigh = [1<<i for i in range(n)]
    for u,v in E:
        neigh[u] |= 1<<v
        neigh[v] |= 1<<u
    best = n
    for s in range(1<<n):
        if s.bit_count() >= best: continue
        union = 0
        for i in range(n):
            if s>>i&1: union |= neigh[i]
        if union == (1<<n)-1: best=s.bit_count()
    star_opt=0
    for f in range(1<<len(E)):
        if f.bit_count() <= star_opt: continue
        I=[e for i,e in enumerate(E) if f>>i&1]
        deg=Counter(v for e in I for v in e)
        if all(deg[u]==1 or deg[v]==1 for u,v in I): star_opt=len(I)
    assert star_opt == n-best
    return star_opt


def check(a,b,E):
    n=a+b; m=len(E)
    # Host labels: 0 is c, 1+v is a_v, 1+n+v is b_v.
    A=set()
    for v in range(n):
        p,q=1+v,1+n+v
        A|={(q,p),(p,0)} if v<a else {(0,p),(p,q)}
    paths=[(1+u,0,1+v) for u,v in E]
    for v in range(n):
        p,q=1+v,1+n+v
        paths.extend(((q,p) if v<a else (p,q),(q,)))
    assert len(A)==2*n
    assert all(len(set(p))==len(p) and all((u,v) in A for u,v in zip(p,p[1:])) for p in paths)
    sets=list(map(set,paths))
    adj=[sum(1<<j for j,t in enumerate(sets) if i!=j and s&t) for i,s in enumerate(sets)]
    C=(1<<m)-1
    expected=[C]
    for v in range(n):
        x,y=1<<(m+2*v),1<<(m+2*v+1)
        expected += [x|sum(1<<i for i,e in enumerate(E) if v in e),x|y]
    expected=sorted(c for c in set(expected) if c and not any(c!=d and c&d==c for d in expected))
    cliques=maximal_cliques(adj)
    assert cliques==expected
    ts=min_transversals(cliques)
    z=source_opt(n,E)
    assert max(map(int.bit_count,ts))==n+z
    for s in ts:
        assert all((s>>(m+2*v)&3) in (1,2) for v in range(n))
        I=[e for i,e in enumerate(E) if s>>i&1]
        deg=Counter(v for e in I for v in e)
        assert all(deg[u]==1 or deg[v]==1 for u,v in I)
        assert s.bit_count()==n+len(I)
    counts['source_graphs']+=1
    counts['maximal_cliques']+=len(cliques)
    counts['minimal_transversals']+=len(ts)
    counts['source_star_subsets_possible']+=1<<m
    counts['domination_subsets_possible']+=1<<n

counts=Counter()
# Exhaust all small bipartite graphs including isolated vertices and degenerate cases.
for a,b in [(1,1),(1,2),(2,2),(2,3),(3,3)]:
    universe=list(product(range(a),range(a,a+b)))
    for mask in range(1<<len(universe)):
        E=[e for i,e in enumerate(universe) if mask>>i&1]
        check(a,b,E)
# Exhaust all source graphs in the exact hardness domain for 3x4.
a,b=3,4
universe=list(product(range(a),range(a,a+b)))
for mask in range(1<<len(universe)):
    E=[e for i,e in enumerate(universe) if mask>>i&1]
    deg=Counter(v for e in E for v in e)
    if all(deg[v]>=2 for v in range(a+b)): check(a,b,E)
# Dense stress controls, deterministic and not a statistical guarantee.
rng=Random(3112026)
for i in range(25):
    a=b=4
    universe=list(product(range(a),range(a,a+b)))
    E=[e for e in universe if rng.random()<0.65]
    check(a,b,E)
print('PASS',dict(sorted(counts.items())))
