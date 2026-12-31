#!/usr/bin/env python3
"""Finite diagnostics only; not the theoretical FPT algorithm."""
from itertools import product, permutations, combinations_with_replacement
from collections import deque
from random import Random
from functools import lru_cache

rng = Random(20261231)


def perm_opt(jobs):
    best = None
    for order in set(permutations(jobs)):
        C = [0, 0, 0]
        for a,b,c in order:
            C[0] += a
            C[1] = max(C[1], C[0])+b
            C[2] = max(C[2], C[1])+c
        if best is None or C[2] < best: best=C[2]
    return best


def clock_path(jobs, T):
    """Independent BFS using exactly the guarded clock letters of the proof."""
    if T < 0: return False
    n=len(jobs); full=(1<<n)-1
    start=(0,0,0,0); Q=deque([start]); seen={start}
    while Q:
        m,A,B,C=Q.popleft()
        if m==full: return True
        nxt=[]
        if A < B: nxt.append((m,A+1,B,C))
        if B < C: nxt.append((m,A,B+1,C))
        if C < T: nxt.append((m,A,B,C+1))
        for i,(a,b,c) in enumerate(jobs):
            if m>>i&1: continue
            if i and jobs[i]==jobs[i-1] and not (m>>(i-1)&1): continue
            if B-A>=a and C-B>=b and C+c<=T:
                nxt.append((m|(1<<i),A+a,B+b,C+c))
        for s in nxt:
            assert 0<=s[1]<=s[2]<=s[3]<=T
            if s not in seen: seen.add(s); Q.append(s)
    return False


def all_machine_orders_opt(jobs):
    """Exact precedence DAG oracle, positive durations; each machine order independent."""
    n=len(jobs); best=10**9
    for orders in product(list(permutations(range(n))),repeat=3):
        adj=[[] for _ in range(3*n)]; deg=[0]*(3*n); C=[0]*(3*n)
        def arc(u,v): adj[u].append(v);deg[v]+=1
        for i in range(n):
            arc(3*i,3*i+1);arc(3*i+1,3*i+2)
        for k,order in enumerate(orders):
            for i,j in zip(order,order[1:]): arc(3*i+k,3*j+k)
        Q=deque(i for i,d in enumerate(deg) if d==0); count=0
        while Q:
            u=Q.popleft();count+=1
            C[u]+=jobs[u//3][u%3]
            for v in adj[u]:
                C[v]=max(C[v],C[u]);deg[v]-=1
                if deg[v]==0:Q.append(v)
        if count==3*n:best=min(best,max(C,default=0))
    return best if n else 0


# Compare direct permutation recursion to guarded words for exact optimum and strict lower bound.
base=list(product(range(1,3),repeat=3)); explicit=0; arbitrary=0
for n in range(0,6):
    for jobs in combinations_with_replacement(base,n):
        opt=perm_opt(jobs)
        assert clock_path(jobs,opt) and not clock_path(jobs,opt-1), (jobs,opt)
        explicit+=1
        if n<=3:
            assert all_machine_orders_opt(jobs)==opt,(jobs,opt)
            arbitrary+=1
for it in range(200):
    jobs=tuple(sorted(tuple(rng.randrange(0,5) for _ in range(3)) for _ in range(rng.randrange(1,7))))
    opt=perm_opt(jobs)
    assert clock_path(jobs,opt) and not clock_path(jobs,opt-1), (jobs,opt)
    explicit+=1
for it in range(24):
    jobs=tuple(tuple(rng.randrange(1,5) for _ in range(3)) for _ in range(4))
    assert all_machine_orders_opt(jobs)==perm_opt(jobs),jobs
    arbitrary+=1
print('clock/permutation exact comparisons:',explicit,'(two thresholds each); independent 3-order comparisons:',arbitrary,flush=True)


# Exact subset oracle vs first/last-deep decomposition for general stateless guarded system.
def deep(z,B):return min(z)>=B

def step(z,t,rev=False):
    (dx,dy),(gx,gy)=t
    if rev:
        src=(z[0]-dx,z[1]-dy); dest=z
    else:
        src=z;dest=(z[0]+dx,z[1]+dy)
    if min(src)<0 or min(dest)<0 or src[0]<gx or src[1]<gy:return None
    return src if rev else dest


def decomposition_case(u,letters,B):
    n=len(letters); full=(1<<n)-1
    positions=[u]* (1<<n)
    for m in range(1,1<<n):
        i=(m&-m).bit_length()-1
        q=positions[m^(1<<i)];w=letters[i][0]
        positions[m]=(q[0]+w[0],q[1]+w[1])
    v=positions[full]
    if min(v)<0:return (False,False,0,0)
    reachable={0}
    for m in range(1<<n):
        if m not in reachable:continue
        for i,t in enumerate(letters):
            if m>>i&1:continue
            if step(positions[m],t) is not None:reachable.add(m|(1<<i))
    exact=full in reachable
    def prefixes(start,rev=False):
        pos=positions if not rev else [(v[0]+u[0]-z[0],v[1]+u[1]-z[1]) for z in positions]
        seen={0};hits=set();allO=False
        for m in range(1<<n):
            if m not in seen:continue
            if deep(pos[m],B):hits.add(m);continue
            if m==full:allO=True
            for i,t in enumerate(letters):
                if m>>i&1:continue
                if step(pos[m],t,rev) is not None:seen.add(m|(1<<i))
        return hits,allO
    A,allO=prefixes(u);Z,_=prefixes(v,True)
    middle=any(not m&k for m in A for k in Z)
    return exact,allO or middle,len(A),len(Z)

ncase=yes=no=both_hit=0
for it in range(3500):
    delta=rng.randrange(1,4); G=rng.randrange(0,4); B=G+4*delta+1
    alphabet=tuple(((rng.randrange(-delta,delta+1),rng.randrange(-delta,delta+1)),(rng.randrange(0,G+1),rng.randrange(0,G+1))) for _ in range(rng.randrange(1,6)))
    letters=tuple(rng.choice(alphabet) for _ in range(rng.randrange(0,10)))
    u=(rng.choice([0,1,max(0,B-2),B-1,B,B+1,2*B,100*B]),rng.choice([0,1,max(0,B-2),B-1,B,B+1,2*B,100*B]))
    ex,decomp,a,z=decomposition_case(u,letters,B)
    assert ex==decomp,(u,letters,B,ex,decomp)
    ncase+=1; yes+=ex; no+=not ex; both_hit+=bool(a and z)
print('guarded-word decomposition exact comparisons:',ncase,'yes',yes,'no',no,'with both interior-hit sets nonempty',both_hit,flush=True)


# Verify every small exterior transition and transition-switch bound under canonical encoding.
def encode(x,y,B):
    if x<B and y<B:return ('K',x,y,0)
    if x>=B and y<B:return ('H',y,0,x-B)
    if x<B and y>=B:return ('V',x,0,y-B)
    return None

count=switch=0
for B in range(1,9):
    for x,y in product(range(B+15),repeat=2):
        e=encode(x,y,B)
        if e is None:continue
        for a,b in product(range(-4,5),repeat=2):
            X,Y=x+a,y+b
            if min(X,Y)<0:continue
            f=encode(X,Y,B)
            if f is None:continue
            count+=1
            if e[0]!=f[0]:
                assert max(x,y,X,Y)<B+4+1
                assert e[-1]<=4 and f[-1]<=4
                switch+=1
            elif e[0]=='H':assert f[1]==e[1]+b and f[-1]==e[-1]+a
            elif e[0]=='V':assert f[1]==e[1]+a and f[-1]==e[-1]+b
            else:assert f[1:3]==(X,Y) and f[-1]==0
print('exterior transition arithmetic checks:',count,'part switches',switch,flush=True)
