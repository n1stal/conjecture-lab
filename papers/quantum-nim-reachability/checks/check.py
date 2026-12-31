#!/usr/bin/env python3
"""Literal flavor-D branch simulation for the universal reachability construction."""
from itertools import product
import random, json


def construct(rows):
    if not rows:
        raise ValueError('nonempty superposition required')
    rows=[tuple(r) for r in rows]
    n=len(rows[0]); assert all(len(r)==n and all(v>=0 for v in r) for r in rows)
    if len(rows)==1: rows*=2
    m=len(rows); B=max((v for r in rows for v in r),default=0); W=2*max(1,B)+1
    names=[]; init=[]
    def heap(name,cap):
        names.append(name);init.append(cap);return len(init)-1
    S=heap('S',1);T=heap('T',m-1)
    P=[heap(f'P{s}',W*(n+1)) for s in range(m)]
    N=[heap(f'N{s}',W*(n+1)) for s in range(m)]
    V=[heap(f'V{s}',W) for s in range(m)]
    U=[heap(f'U{s}',W) for s in range(m)]
    A=[heap(f'A{i}',m*W) for i in range(n)]
    C=[[heap(f'C{s},{i}',W) for i in range(n)] for s in range(m)]
    moves=[]
    for s in range(m):
        moves.extend([((S,1),(P[s],W*(n+1))),
                      ((T,1),(N[s],W*(n+1))),
                      ((P[s],W),(V[s],W)),
                      ((N[s],W),(U[s],W)),
                      ((V[s],W),(U[s],W))])
    checks=[(len(moves),None)]
    for i in range(n):
        for s in range(m):
            moves.append(((P[s],W),(A[i],W)))
        for s in range(m):
            moves.extend([((N[s],W),(C[s][i],W)),
                          ((A[i],W-rows[s][i]),(C[s][i],W))])
        checks.append((len(moves),i))
    return rows,tuple(init),moves,A,checks


def simulate(rows):
    rows,init,moves,A,checks=construct(rows)
    m=len(rows);n=len(A); S={init}; peak=1; steps=0; transitions=0
    boundaries=dict(checks)
    for mv in moves:
        out=set()
        for h,a in mv:
            succ=set()
            for st in S:
                if st[h]>=a:
                    succ.add(st[:h]+(st[h]-a,)+st[h+1:]);transitions+=1
            assert succ, ('illegal alternative',rows,mv,S)
            out |= succ
        S=out; steps+=1;peak=max(peak,len(S))
        # Explicit generous polynomial bounds; actual tighter count not assumed.
        assert len(S)<=64*m*(m+1), (rows,steps,len(S))
        if steps in boundaries:
            i=boundaries[steps]
            assert len(S)<=m
            if i is not None:
                seen={tuple(st[A[j]] for j in range(i+1)) for st in S}
                assert seen=={r[:i+1] for r in rows}
    target=set()
    for r in rows:
        st=[0]*len(init)
        for h,v in zip(A,r):st[h]=v
        target.add(tuple(st))
    assert S==target, (rows,S,target)
    return steps,transitions,peak,len(S),len(init)


def main():
    rng=random.Random(261231)
    counts=dict(instances=0,steps=0,realization_transitions=0,max_width=0,max_heaps=0,duplicates=0,zero_columns=0,single_row=0)
    def check(rows):
        steps,tr,peak,count,heaps=simulate(rows)
        counts['instances']+=1;counts['steps']+=steps;counts['realization_transitions']+=tr
        counts['max_width']=max(counts['max_width'],peak);counts['max_heaps']=max(counts['max_heaps'],heaps)
        if len(set(rows))<len(rows):counts['duplicates']+=1
        if len(rows[0])==0:counts['zero_columns']+=1
        if len(rows)==1:counts['single_row']+=1
    for m in range(1,5):
        for n in range(4):
            if m*n>10: continue
            for entries in product(range(2),repeat=m*n):
                check(tuple(tuple(entries[s*n:s*n+n]) for s in range(m)))
    for trial in range(300):
        m=rng.randrange(1,18);n=rng.randrange(0,12)
        cap=rng.choice([1,2,7,10**18])
        rows=tuple(tuple(rng.randint(0,cap) for _ in range(n)) for s in range(m))
        check(rows)
    return counts

if __name__=='__main__': print(json.dumps({'status':'PASS',**main()},indent=2,sort_keys=True))
