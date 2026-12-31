"""Finite diagnosis of subset-incidence graph construction; not exhaustive graph labelings."""
from itertools import combinations, product
from math import comb
from random import Random

def subsets(n,k):
    return [t for k0 in range(1,k+1) for t in combinations(range(n),k0)]

def group_add(x,y,moduli):
    return tuple((a+b)%m for a,b,m in zip(x,y,moduli))

def sum_group(xs,moduli):
    z=(0,)*len(moduli)
    for x in xs:
        z=group_add(z,x,moduli)
    return z

def good_positions(xs,h,moduli):
    zero=(0,)*len(moduli)
    ans={}
    for t in subsets(len(xs),min(h,len(xs))):
        if sum_group((xs[i] for i in t),moduli)==zero:
            for i in t:
                ans.setdefault(i,t)
    return ans

def check_graph(n,K,moduli,rng):
    h=1
    for m in moduli:
        h*=m
    ts=subsets(n,K)
    left=[(i,t) for i in range(n) for t in ts]
    right=[(s,j) for s in ts for j in range(n)]
    Gleft=[[] for _ in left]
    Gright=[[] for _ in right]
    for v,(i,t) in enumerate(left):
        for w,(s,j) in enumerate(right):
            if i in s and j in t:
                Gleft[v].append(w); Gright[w].append(v)
    e=sum(map(len,Gleft))
    assert len(left)+len(right)==2*n*sum(comb(n,k) for k in range(1,K+1))
    assert e==n*n*sum(comb(n-1,k) for k in range(K))**2
    assert all(Gleft) and all(Gright)
    seen={(0,0)}; stack=[(0,0)]
    while stack:
        p,v=stack.pop()
        for w in (Gleft[v] if p==0 else Gright[v]):
            u=(1-p,w)
            if u not in seen:
                seen.add(u); stack.append(u)
    assert len(seen)==len(left)+len(right)
    fL=[tuple(rng.randrange(m) for m in moduli) for _ in left]
    fR=[tuple(rng.randrange(m) for m in moduli) for _ in right]
    sL=[sum_group((fR[w] for w in ns),moduli) for ns in Gleft]
    sR=[sum_group((fL[v] for v in ns),moduli) for ns in Gright]
    A=[[sum_group((fR[w] for w,(s,j0) in enumerate(right) if j==j0 and i in s),moduli)
        for j in range(n)] for i in range(n)]
    B=[[sum_group((fL[v] for v,(i0,t) in enumerate(left) if i==i0 and j in t),moduli)
        for j in range(n)] for i in range(n)]
    assert all(sL[v]==sum_group((A[i][j] for j in t),moduli) for v,(i,t) in enumerate(left))
    assert all(sR[w]==sum_group((B[i][j] for i in s),moduli) for w,(s,j) in enumerate(right))
    goodA=[good_positions(row,h,moduli) for row in A]
    goodB=[good_positions([B[i][j] for i in range(n)],h,moduli) for j in range(n)]
    assert min(map(len,goodA))>=n-h+1 and min(map(len,goodB))>=n-h+1
    cells=[(i,j) for i in range(n) for j in range(n) if j in goodA[i] and i in goodB[j]]
    assert len(cells)>=n*(n-2*h+2)
    Lidx={v:i for i,v in enumerate(left)}
    Ridx={v:i for i,v in enumerate(right)}
    for i,j in cells:
        v=Lidx[i,goodA[i][j]]; w=Ridx[goodB[j][i],j]
        assert w in Gleft[v]
        assert sL[v]==sR[w]==(0,)*len(moduli)
    return len(left)+len(right), e, len(cells)

def main():
    rng=Random(170103)
    count=0;good=0
    for K,n,moduli in [(2,3,(2,)),(3,5,(2,)),(3,5,(3,)),(4,7,(2,2)),(4,7,(4,)),(3,7,(3,))]:
        for _ in range(4):
            v,e,c=check_graph(n,K,moduli,rng)
            count+=1;good+=c
        print(K,n,moduli,v,e)
    print("checked instances",count,"doubly-good cells",good)
if __name__=="__main__":
    main()
