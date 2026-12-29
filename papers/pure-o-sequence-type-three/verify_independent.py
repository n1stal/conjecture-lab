"""Fresh R3: no code or data imported from author. Entirely integer checks."""
from itertools import product, combinations
from collections import Counter
from math import comb
from random import Random
from functools import lru_cache
from hashlib import sha256
rng=Random(959710)
@lru_cache(None)
def principal(box):
    a=[1]
    for v in box:
        pref=[0]
        for x in a: pref.append(pref[-1]+x)
        n=len(a)
        a=[pref[min(n,i+1)]-pref[max(0,i-v)] for i in range(n+v)]
    return a
def union(gs):
    e=sum(gs[0]); n=len(gs); h=[0]*(e+1)
    for k in range(1,n+1):
        for sub in combinations(gs,k):
            for i,a in enumerate(principal(tuple(map(min,zip(*sub))))):
                h[i]+=a if k%2 else -a
    assert h[e]==n
    return h
def direct(gs):
    counter=Counter(map(sum,set().union(*(set(product(*(range(a+1) for a in g))) for g in gs))))
    return [counter[i] for i in range(sum(gs[0])+1)]
def shadow(gs,steps):
    cur=set(gs); out=[len(cur)]
    for j in range(steps):
        cur={g[:i]+(v-1,)+g[i+1:] for g in cur for i,v in enumerate(g) if v}
        out.append(len(cur))
    return out
def defect(h,i): return h[i-1]*h[i+1]-h[i]**2
g=[(14,10,10),(6,7,21),(4,4,26)]; h=union(g)
assert h==direct(g)
assert h[24:27]==[122,111,101] and defect(h,25)==1
for sub in combinations(g,2):
    h2=direct(sub);assert max(defect(h2,i) for i in range(1,34))<=0
print("Small: two independent full h calculations, h[24:27]=", h[24:27], "D25=1, all three deletions globally LC.")
ct=0
for s in (1,2,3,7):
    e=150*s;gs=[(66*s,42*s,42*s),(30*s,30*s,90*s),(20*s,20*s,110*s)]
    extra=[(a,b,e-a-b) for a,b in product(range(30*s+1),repeat=2) if (a,b,e-a-b) not in gs]
    for t in (3,4,6,9):
        A=gs+rng.sample(extra,t-3);h=union(A)
        for k in range(40*s,41*s+2): assert h[e-k]==comb(k+2,2)+(30*s+1)**2;ct+=1
    if s==1:
        A=gs+extra
        H=shadow(A,42)
        assert len(A)==962 and all(H[k]==comb(k+2,2)+961 for k in (40,41,42))
print("Ternary:",ct,"ranks checked, plus maximal-padded t=962 explicit descending shadow.")
ct=0
for r in range(4,9):
    for L in (1,2,3,6):
        V=r*L+1;e=6*r*L+6;F=(V,V,e-2*V)+(0,)*(r-3)
        B=(L,)*(r-1)+(e-(r-1)*L,)
        for t in (2,3,5):
            gs=[F,B]
            while len(gs)<t:
                base=tuple(rng.randrange(L+1) for _ in range(r-1))
                G=base+(e-sum(base),)
                if G not in gs: gs.append(G)
            H=union(gs);assert H[1]==r
            for k in range((r-1)*L,r*L+2): assert H[e-k]==comb(k+2,2)+(1+L)**(r-1);ct+=1
print("Higher r:",ct,"rank equalities; small L not claimed to yield positive defect.")
ct=0
for e in (3001,6007,12009,15000):
    for z in range(12):
        # choose integer points inside the boxes, rounding inward exactly
        gs=[]
        for a,b in [(66,42),(30,30),(20,20),(12,13)]:
            p=[rng.randint(((20*v-1)*e+2999)//3000,((20*v+1)*e)//3000) for v in (a,b)]
            gs.append(tuple(p+[e-sum(p)]))
        H=union(gs)
        Ks=list(range((404*e+1499)//1500+1, 408*e//1500))
        assert len(Ks)*1000>=e
        assert min(defect(H,e-k) for k in Ks)*1000>=e*e
        ct+=len(Ks)
print("Perturbation:",ct,"integer inequalities on 48 samples, including nonmultiples of 150.")
for r in range(3,8):
    for tp in (5,6,8):
        e=3*tp;t=tp+r-3
        base=[(tp,tp,tp)]+[(3*tp-i,i,0) for i in range(tp-1)]
        A=[g+(0,)*(r-3) for g in base]+[tuple(e if j==i else 0 for j in range(r)) for i in range(3,r)]
        H=shadow(A,2);assert H==[t,t+2,t+5] and H[0]*H[2]-H[1]**2==t-4 
print("Exact-codimension APN extension: 15 independent top-shadow computations.")
