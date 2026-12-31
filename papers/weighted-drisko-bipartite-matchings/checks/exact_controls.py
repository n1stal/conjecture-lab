from random import Random
from fractions import Fraction as Q
from collections import Counter
import itertools
rng=Random(210712881)
stats=Counter()
def partials(F,n):
    S={()}
    for i,Fi in enumerate(F):
        T=set(S)
        for R in S:
            if len(R)>=n-1: continue
            A={a for _,a,b in R}; B={b for _,a,b in R}
            for a,b in Fi:
                if a not in A and b not in B: T.add(R+((i,a,b),))
        S=T
    return S
def check(F,w,R,l,n,opt=False,K=None):
    R=tuple(R); m=len(R); used={i for i,a,b in R}; P={a:j+1 for j,(i,a,b) in enumerate(R)}; Qm={b:j+1 for j,(i,a,b) in enumerate(R)}
    def c(e): return w[e]-l
    sub=[0]+[c((a,b)) for i,a,b in R]
    cost=lambda M: sum(c((a,b)) for i,a,b in M)
    A=[[] for j in range(m+1)]
    for i,Fi in enumerate(F):
        if i in used: continue
        arcs=[(P.get(a,0),Qm.get(b,0),i,c((a,b))-sub[Qm.get(b,0)],(a,b)) for a,b in Fi]
        for j in range(1,m+1):
            arcs += [(0,j,i,-sub[j],None),(j,0,i,0,None)]
        for x in arcs: A[x[0]].append(x)
        flow=[x for x in arcs if x[4] is not None]
        aa={a for a,b in Fi}; bb={b for a,b in Fi}
        for j,(_,a,b) in enumerate(R,1):
            if a not in aa: flow.append((j,0,i,0,None))
            if b not in bb: flow.append((0,j,i,-sub[j],None))
        assert Counter(x[0] for x in flow)==Counter(x[1] for x in flow)
        assert sum(x[3] for x in flow)==sum(c(e) for e in Fi)-cost(R)
        if opt: assert sum(x[3] for x in flow)<0
        stats['color_circulations']+=1
    neg=0
    def cycle(C,V):
        nonlocal neg
        add=[(i,*e) for a,b,i,z,e in C if e is not None]
        ret=[r for j,r in enumerate(R,1) if j not in V]
        M=ret+add
        assert len({a for i,a,b in M})==len({b for i,a,b in M})==len({i for i,a,b in M})==len(M)
        assert all((a,b) in F[i] for i,a,b in M)
        z=sum(x[3] for x in C)
        assert cost(M)-cost(R)==z
        v=sum(x[4] is None for x in C)
        assert len(M)==m+(0 in V)-v
        stats[f'cycle_virtual_{v}']+=1
        stats[f'cardinality_change_{len(M)-m}']+=1
        if len(C)==1:
            stats['root_loop' if 0 in V else 'internal_loop']+=1
            if C[0][4] in {(a,b) for i,a,b in R}:
                assert z==0
                stats['overlap_zero_loop']+=1
        if z<0:
            neg+=1
            if opt:
                assert len(M)==n and sum(w[a,b] for i,a,b in M)<=K
    for s in range(m+1):
        def dfs(cur,C,V,L):
            for x in A[cur]:
                a,b,i,z,e=x
                if i in L or b<s: continue
                if b==s: cycle(C+[x],V)
                elif b not in V: dfs(b,C+[x],V|{b},L|{i})
        dfs(s,[],{s},set())
    if opt:
        assert neg
        stats['optimized_families']+=1
        stats['negative_cycles_optimized']+=neg
    else: stats['arbitrary_R_families']+=1
for n,count in [(1,20),(2,35),(3,35),(4,16)]:
    for t in range(count):
        A=n+rng.randrange(3); B=n+rng.randrange(3)
        F=[]
        for i in range(2*n-1):
            if F and rng.random()<.25: F.append(rng.choice(F))
            else: F.append(tuple(zip(rng.sample(range(A),n),rng.sample(range(B),n))))
        w={e:rng.randint(-6,6) if t%5 else 0 for Fi in F for e in Fi}
        K=max(sum(w[e] for e in Fi) for Fi in F)
        S=partials(F,n)
        W=lambda R:sum(w[a,b] for i,a,b in R)
        lstar=max(Q(K-W(R),n-len(R)) for R in S)
        l=lstar+Q(1,2*n)
        g,R=min((W(R)-l*len(R),R) for R in S)
        assert 0<g-K+n*l<=Q(1,2)
        stats['partial_matchings_enumerated']+=len(S)
        check(F,w,R,l,n,True,K)
        if n>1: check(F,w,rng.choice(sorted(S)),Q(rng.randint(-4,4)),n)
for n in range(2,7):
    F=[tuple((i,i) for i in range(n))]*(n-1)+[tuple((i,(i+1)%n) for i in range(n))]*(n-1)
    assert len(set(itertools.chain(*F)))==2*n
    # enumerate n-edge colorful choices by two perfect matching types
    for P in [F[0],F[-1]]:
        assert sum(all(e in Fi for e in P) for Fi in F)==n-1
    stats['sharpness_instances']+=1
print('PASS',dict(sorted(stats.items())))
