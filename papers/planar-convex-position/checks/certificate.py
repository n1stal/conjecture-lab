#!/usr/bin/env python3
"""Exhaustive certificate check using unbounded Python integers. Python >=3.10."""
from collections import Counter
from itertools import combinations,product
from math import comb
if not __debug__:
    raise SystemExit("Run without -O or -OO so the certificate checks are enabled.")

# Published counts, independently rechecked by permutation enumeration.
EXPECTED = {3: (3, 29), 4: (24, 2296), 5: (115, 115754), 6: (465, 6292378)}

def paths(m,l,r,T,sig):
    # Endpoint ghosts represented by sites 1,m (common d0^{-l}dm^{-r}
    # factored out). Arity m; endpoints 0 and m+1 always barriers.
    intervals=[(a,b) for a in range(m) for b in range(a+2,m+2)]+[(0,m+1)]
    ans=Counter()
    def rec(S,j,A,B,D):
        if j==m:
            ans[tuple(sorted(D))]+=1
            return
        t,c=S[j]
        side=B if c else A
        for i in range(1,m+1):
            if i in A or i in B:continue
            a=max(x for x in side if x<i)
            b=min(x for x in side if x>i)
            if not a<t<b:continue
            # D collects unused denominator factors, plus numerator factors.
            # Each denominator can be used at most once except full interval.
            d=D.copy()
            d.remove((a,b))
            d.extend([(a,min(i,t)),(max(i,t),b)])
            rec(S,j+1,A if c else A+[i],B+[i] if c else B,d)
    for i,j in product(range(l+1),range(r+1)):
        S=[(1,0)]*i+[(1,1)]*(l-i)+[(m,0)]*j+[(m,1)]*(r-j)+list(zip(T,sig))
        rec(S,0,[0,m+1],[0,m+1],intervals)
    assert ans
    return ans
def trim(W):
    # Factor all common interval lengths out of this particular difference.
    common=None
    for k,v in W.items():
        if v:
            common=Counter(k) if common is None else common & Counter(k)
    C=Counter()
    for k,v in W.items():
        if v:C[tuple((Counter(k)-common).elements())]+=v
    return C
def expand(m,W):
    B=comb(m+2,2)+1
    H=[B**i for i in range(m+1)]
    def rec(P):
        cnt=Counter(u for k,v,off in P for u in k)
        if not cnt:
            A={}
            for k,v,off in P:A[off]=A.get(off,0)+v
            return A
        a,b=max(cnt,key=lambda e:cnt[e]*(e[1]-e[0]-1))
        x=(a,b)
        C=[];D=[]
        for k,v,off in P:
            if x in k:
                h=list(k)
                h.remove(x)
                C.append((tuple(h),v,off))
            else:D.append((k,v,off))
        A=rec(C)
        Z=rec(D)
        for j in H[a:b]:
            for h,t in A.items():
                if t:Z[h+j]=Z.get(h+j,0)+t
        return Z
    return rec([(tuple((a,b) for a,b in k if b-a>1),v,sum(H[a]for a,b in k if b-a==1))for k,v in W.items() if v])
def verify(m):
    cases=zero=total=peak=0
    for l in range(1,m-1):
        for r in range(min(l,m-l-2)+1):
            k=m-l-r
            for T in combinations(range(1,m+1),k):
                P=paths(m,l,r,T,[0]*k)
                for s in product((0,1), repeat=k-1):
                    if not any(s):continue
                    Z=paths(m,l,r,T,[0,*s])
                    Z.subtract(P)
                    W=trim(Z)
                    cases+=1
                    D=expand(m,W)
                    assert all(a>=0 for a in D.values()),(m,l,r,T,s)
                    seen=sum(a>0 for a in D.values())
                    if not seen:zero+=1
                    total+=seen
                    peak=max(peak,len(D))
    expected=sum(comb(m,m-l-r)*((1<<(m-l-r-1))-1)
                 for l in range(1,m-1)for r in range(min(l,m-l-2)+1))
    assert expected==cases
    assert (cases, total)==EXPECTED[m] and zero==0, (m, cases, total, zero)
    print('m',m,'comparisons',cases,'zero polynomials',zero,'positive monomials',total,'peak dictionary',peak)
if __name__=='__main__':
    for m in (3,4,5,6):verify(m)
