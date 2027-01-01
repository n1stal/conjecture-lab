#!/usr/bin/env python3
"""Independent exact finite diagnostics. Not the theorem proof."""
import sys
if sys.flags.optimize:
    raise SystemExit("Run without -O: assertions are diagnostics.")
from itertools import combinations,combinations_with_replacement
from functools import lru_cache
import json
from pathlib import Path
import random

def psize(k):
    H=k+1
    return (H*k+1,H*(k+1),H*(2*k+1))
def capacity(k,a):return (k+1)**2*(2*k+1-a)+a
def weighted(k,x):return k*x[0]+(k+1)*x[1]+(2*k+1)*x[2]
def b(k,a):return (k+1)*(2*k+1-a)
def rows(k,a):
    p,q,r=psize(k); s=capacity(k,a)
    for z in range(s//r+1):
        for y in range((s-r*z)//q+1):
            for x in range((s-r*z-q*y)//p+1):
                yield (x,y,z)
@lru_cache(None)
def tight(k,a):
    p,q,r=psize(k); s=capacity(k,a); target=b(k,a)
    out=[]
    # Enumerate independently by x2,x3 and solve exact auxiliary equality
    for z in range(s//r+1):
        for y in range((s-r*z)//q+1):
            n=target-(k+1)*y-(2*k+1)*z
            if n>=0 and n%k==0:
                x=n//k
                if p*x+q*y+r*z<=s:out.append((x,y,z))
    expect=[(0,2*k+1-a,0),(a,0,k+1-a)]
    assert sorted(out)==sorted(expect),(k,a,out,expect)
    return tuple(out)
def data(w):
    m=len(w); A=sum(w); k=max(w)
    return k, (A//2,m*(2*k+1)//2-A//2,m*(k+1)//2-A//2)
def oracle(w):
    A=sum(w)
    return tuple(c for c in combinations(range(len(w)),len(w)//2)
                 if A%2==0 and sum(w[i] for i in c)==A//2)
def dp(w,use_tight):
    if sum(w)%2:
        # Fixed NO instance: one machine of speed one at threshold one.
        sizes, demand, capacity_one = (1,2,3), (1,1,1), 1
        return sum(p*x for p,x in zip(sizes,demand)) <= capacity_one
    k,n=data(w)
    p=psize(k); m=len(w)
    assert len(set(p))==3 and min(p)>0 and min(n)>0
    assert weighted(k,n)==sum(b(k,a) for a in w)
    states={(0,0,0)}
    for a in w:
        options=tight(k,a) if use_tight else tuple(rows(k,a))
        new=set()
        for u in states:
            for v in options:
                z=tuple(x+y for x,y in zip(u,v))
                if all(x<=y for x,y in zip(z,n)):new.add(z)
        states=new
    return n in states
def main():
    allrows=cases=0
    for k in range(1,21):
        for a in range(1,k+1):
            r=list(rows(k,a));allrows+=len(r);cases+=1
            assert all(weighted(k,x)<=b(k,a) for x in r)
            assert sorted(x for x in r if weighted(k,x)==b(k,a))==sorted(tight(k,a))
    tight_cases=0
    for k in range(1,101):
        for a in range(1,k+1):tight(k,a);tight_cases+=1
    n_yes=n_no=n_odd=full_cases=0
    checked=[]
    for m in (2,4,6,8):
        for weights in combinations_with_replacement(range(1,7),m):
            A=sum(weights); source=bool(oracle(weights))
            assert dp(weights,True)==source
            all_physical=(m<=4 and max(weights)<=4 and A%2==0)
            if all_physical:
                assert dp(weights,False)==source
                full_cases+=1
            checked.append({'weights':weights,'source':source,'physical_dp':all_physical,'odd':bool(A%2)})
            n_yes+=source;n_no+=not source;n_odd+=bool(A%2)
    # Large binary values and direct subset witnesses; independent local selector algebra.
    rng=random.Random(20261231)
    for bits in (32,128,512):
        for i in range(6):
            w=[rng.randrange(1<<(bits-1),1<<bits) for _ in range(4)]
            if i%2==0:w=w+w
            else:w=w+[1,2,3,4]
            A=sum(w)
            if A%2:continue
            k,n=data(w);p=psize(k);assert weighted(k,n)==sum(b(k,a) for a in w)
            for S in oracle(w):
                sx=set(S); cfg=[(a,0,k+1-a) if i in sx else (0,2*k+1-a,0) for i,a in enumerate(w)]
                assert tuple(map(sum,zip(*cfg)))==n
                assert all(sum(x*y for x,y in zip(p,r))<=capacity(k,a) for r,a in zip(cfg,w))
    # Fixed NO odd-sum map and explicit k=1 edge.
    assert not dp((1,2),False)
    assert dp((1,1),False)
    summary={'all_physical_row_cases':cases,'physical_rows':allrows,'tight_cases':tight_cases,
             'global_instances':len(checked),'yes':n_yes,'no':n_no,'odd':n_odd,'full_dp_cases':full_cases}
    if len(sys.argv)>1:
        with Path(sys.argv[1]).open('x',encoding='utf-8') as output:
            json.dump({'summary':summary,'instances':checked}, output,sort_keys=True,indent=2)
            output.write('\n')
    print(json.dumps(summary,sort_keys=True))
    print("PASS exact diagnostics")
if __name__=="__main__":main()
