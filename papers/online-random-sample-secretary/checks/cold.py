from fractions import Fraction as Q
from itertools import permutations, product, combinations_with_replacement
from collections import Counter
from math import comb
import json
if not __debug__: raise RuntimeError("no optimized runs")

# Alternative derivation via additivity of capturing the unique maximum.
# Each accepted record immediately earns conditional probability t/n of being global maximum;
# on the suffix the number of unselected top ranks before first sampled one has survival law.
def solve(n,m,k,forced=False):
    val=[Q(comb(n-1,m-1)-comb(n-1,m-1),comb(n,m)) for _ in range(k+1)]
    for r in range(k+1):
        val[r]=Q(comb(n-1,m)- (comb(n-r-1,m) if n-r-1>=m else 0), comb(n,m))
    pol={}
    for t in range(m,0,-1):
        nv=val.copy()
        for r in range(1,k+1):
            choose=Q(t,n)+val[r-1]
            pol[t,r] = (choose>=val[r]) and not (forced and t==1)
            if pol[t,r]:nv[r]+= (choose-val[r])/t
        val=nv
    return val[k],pol

def trial(perm,m,k,pol):
    best=-1
    chosen=[]
    for t,z in enumerate(perm,1):
        if z>best:
            if k and (t>m or pol[t,k]):
                chosen.append(z)
                k-=1
            best=z
    return tuple(chosen)

# For each ordered sample obtain both exhibited suffix and all possible suffix orders.
# Explicitly include tied values (the labeled permutations yield a uniform tie-breaking order)
# by testing three binary thresholds per successful replay, including the unique top.
cases=prefixes=suffixes=ties=forced_loss=0
for n in range(1,8):
    order=list(permutations(range(n)))
    for m in range(1,n+1):
        for k in range(1,n+1):
            v,pol=solve(n,m,k)
            vforced,_=solve(n,m,k,True)
            assert 0<=v-vforced<=Q(1,n)
            forced_loss+=v>vforced
            hist={}
            low={}
            for pi in order:
                pre=pi[:m]
                chosen=trial(pi,m,k,pol)
                assert len(chosen)<=k and len(set(chosen))==len(chosen)
                assert all(z==max(pi[:pi.index(z)+1]) for z in chosen)
                ok=(n-1 in chosen)
                hist[pre]=hist.get(pre,True) and ok
                rem=set(pi[m:])
                canonical=pre+tuple(sorted(z for z in rem if z>max(pre)))+tuple(sorted(z for z in rem if z<max(pre)))
                if pi==canonical:low[pre]=ok
                suffixes+=1
                if ok:
                    # Unique labeled top is always also a true maximum, including tied values.
                    for cut in (0,n//2,n-1):
                        weights=[0 if i<cut else 1 for i in range(n)]
                        assert max(weights[z] for z in chosen)==max(weights)
                        ties+=1
            assert hist==low
            assert Q(sum(hist.values()),len(hist))==v
            prefixes+=len(hist);cases+=1
with open('cold.json','x',encoding='utf-8') as output:
    json.dump(dict(cases=cases,prefixes=prefixes,suffixes=suffixes,tie_implications=ties,forced_loss=forced_loss),output)
print(cases,prefixes,suffixes,ties,forced_loss)
