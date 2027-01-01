"""Independent exact threshold-family and asymptotic-gap diagnostics."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, permutations
from math import comb
import json
if not __debug__: raise RuntimeError('checks require assertions')

def exact_suffix(n,m,r):
    if r<0: raise ValueError
    num=sum(comb(n-d-1,m-1) for d in range(1,min(r,n-m)+1))
    return Q(num,comb(n,m))

def source_lower(n,m,r):
    p=Q(m,n)
    return (1-p)*(1-(1-p)**r)

def evaluate(n,m,k,bs):
    # Direct forward probability law of selection count; source Theorem 2 formula.
    f=[Q(1)]+[Q(0)]*k; pref=Q(0)
    for t in range(1,m+1):
        cap=sum(t>b for b in bs)
        nxt=[Q(0)]*(k+1)
        for j in range(k+1):
            can=j<cap
            if can: pref+=f[j]/n
            nxt[j]+=f[j]*(1-Q(1,t)) if can else f[j]
            if can: nxt[j+1]+=f[j]/t
        assert sum(nxt)==1
        f=nxt
    exact=pref+sum(f[j]*exact_suffix(n,m,k-j) for j in range(k+1))
    lower=pref+sum(f[j]*source_lower(n,m,k-j) for j in range(k+1))
    return exact,lower

def bellman(n,m,k):
    # Independent state formulation V(t,r,s) where s=sample running max picked.
    p=Q(m,n); nxt={(r,s):s*p+exact_suffix(n,m,r) for r in range(k+1) for s in [0,1]}
    cap=[0]*m
    for t in range(m,0,-1):
        cur={}
        for r in range(k+1):
            skip=nxt[r,0]; pick=nxt[r-1,1] if r else Q(-1)
            if r and pick>=skip: cap[t-1]=max(cap[t-1],k-r+1)
            for s in [0,1]: cur[r,s]=nxt[r,s]*(1-Q(1,t))+max(skip,pick)/t
        if t==2: forced=cur[k,0]
        if m==1: forced=nxt[k,0]
        nxt=cur
    assert cap==sorted(cap)
    bs=tuple(next((t-1 for t,c in enumerate(cap,1) if c>=s),m) for s in range(1,k+1))
    return nxt[k,0],forced,bs

cases=families=positive_gaps=forced_strict=0
for n in range(1,10):
    for m in range(1,n+1):
        for k in range(1,min(n,4)+1):
            v,forced,bs=bellman(n,m,k)
            assert evaluate(n,m,k,bs)[0]==v
            best=bestforced=bestlower=Q(-1)
            for b in combinations_with_replacement(range(m+1),k):
                exact,lower=evaluate(n,m,k,b)
                best=max(best,exact); families+=1
                assert lower<=exact
                positive_gaps+=(lower<exact)
                if n>k: assert exact-lower<=Q(k*(k+1),2*(n-k))
                if b[0]>=1: bestforced=max(bestforced,exact); bestlower=max(bestlower,lower)
            assert best==v and bestforced==forced
            assert 0<=v-forced<=Q(1,n)
            forced_strict+=(v>forced)
            if n>k: assert 0<=v-bestlower<=Q(1,n)+Q(k*(k+1),2*(n-k))
            cases+=1
# p=0 worst-case cardinality of relative order histories up to unique maximum.
pzero=0
for n in range(1,9):
    for k in range(1,n+1):
        # every deterministic sequence of accepting increasing records picks at most k;
        # uniform random k-subsets of positions attains exact k/n on all arrival orders.
        from itertools import combinations
        schedules=list(combinations(range(1,n+1),k))
        for t in range(1,n+1):
            assert Q(sum(t in s for s in schedules),len(schedules))==Q(k,n)
            pzero+=1
with open('thresholds.json','x',encoding='utf-8') as f:
    json.dump({'cases':cases,'threshold_families':families,'strict_geometric_gap':positive_gaps,'strict_initial_skip_loss':forced_strict,'pzero_position_checks':pzero},f,indent=2)
print('PASS',cases,families,positive_gaps,forced_strict,pzero)
