from fractions import Fraction as Q
from itertools import combinations, product, permutations
from random import Random
from collections import Counter
import hashlib
rng=Random(3112026)
stats=Counter()
def assignments(F, n):
    unique=sorted(set(e for f in F for e in f))
    lab={e:tuple(i for i,f in enumerate(F) if e in f) for e in unique}
    rows=[(0,())]
    for k in range(1,n+1):
        for E in combinations(unique,k):
            if len({a for a,b in E})!=k or len({b for a,b in E})!=k:continue
            for colors in product(*(lab[e] for e in E)):
                if len(set(colors))==k:rows.append((k,tuple(zip(colors,E))))
    return rows
def audit(F,w,n):
    S=assignments(F,n)
    W=lambda R:sum(w[e] for i,e in R)
    K=max(sum(w[e] for e in f) for f in F)
    optfull=min(W(R) for k,R in S if k==n)
    assert optfull<=K
    P=[(k,R) for k,R in S if k<n]
    L=max(Q(K-W(R),n-k) for k,R in P)
    lam=L+Q(1,10*n)
    g=min(W(R)-k*lam for k,R in P)
    assert Q(0)<g-K+n*lam<=Q(1,10)
    ties=[(k,R) for k,R in P if W(R)-k*lam==g]
    # Choose one or both extremal minimizers; independent full match enumeration.
    for m,R in {ties[0],ties[-1]}:
        A={e[0]:j for j,(i,e) in enumerate(R,1)}
        B={e[1]:j for j,(i,e) in enumerate(R,1)}
        c=lambda e:Q(w[e])-lam
        u={i for i,e in R}
        unused=[i for i in range(len(F)) if i not in u]
        for colors in {tuple(unused[:m+1]),tuple(unused[-(m+1):])}:
            opts=[]
            for i in colors:
                z=[]
                for e in F[i]:
                    a,b=e; x,y=A.get(a,0),B.get(b,0)
                    z.append((x,y,c(e)-(c(R[y-1][1]) if y else 0),i,e))
                for j,(_,e) in enumerate(R,1):
                    z.extend(((0,j,-c(e),i,None),(j,0,Q(0),i,None)))
                opts.append([None]+z)
            found=0
            # test cycles by Cartesian color choice, then directed degrees and connectivity.
            for X in product(*opts):
                E=[e for e in X if e is not None]
                if not E:continue
                V={e[0] for e in E}
                if len(V)!=len(E) or {e[1] for e in E}!=V:continue
                succ={e[0]:e[1] for e in E}
                q=next(iter(V));seen={q};v=succ[q]
                while v not in seen:
                    seen.add(v);v=succ[v]
                if v!=q or seen!=V:continue
                result=[r for j,r in enumerate(R,1) if j not in V]+[(i,e) for a,b,d,i,e in E if e is not None]
                assert len({i for i,e in result})==len({e[0] for i,e in result})==len({e[1] for i,e in result})==len(result)
                assert all(e in F[i] for i,e in result)
                cost=sum(d for a,b,d,i,e in E)
                assert W(result)-len(result)*lam-g==cost
                assert len(result)==m+int(0 in V)-sum(e is None for a,b,d,i,e in E)
                stats["cycles"]+=1
                if cost<0:
                    found+=1
                    assert len(result)==n and W(result)<=K
                    stats["negative_cycles"]+=1
            assert found
            stats["color_subset_tests"]+=1
        stats["minimizers"]+=1
    stats["colored_matchings"]+=len(S)
    stats["families"]+=1
# Exhaust every ordered triple of size-two matchings in K_{2,3}, weights zero or pseudorandom.
Fs=[tuple(zip(range(2),p)) for p in permutations(range(3),2)]
for i,F in enumerate(product(Fs,repeat=3)):
    w={e:(0 if i%7==0 else rng.randrange(-8,9)) for f in F for e in f}
    audit(F,w,2)
for n,count in [(1,20),(2,40),(3,45),(4,16)]:
    for t in range(count):
        A=n+1+rng.randrange(2);B=n+1+rng.randrange(2)
        F=[tuple(zip(rng.sample(range(A),n),rng.sample(range(B),n))) for j in range(2*n-1)]
        if t%5==0:F[-1]=F[0]
        w={e:(0 if t%4==0 else rng.randrange(-10,11)) for f in F for e in f}
        audit(F,w,n)
print("PASS",dict(sorted(stats.items())))
