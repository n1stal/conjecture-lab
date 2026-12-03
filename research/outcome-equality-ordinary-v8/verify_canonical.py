#!/usr/bin/env python3
"""Independent standard-library verifier of ordinary sharp-facet rank."""
import collections,itertools,json
from pathlib import Path
P=Path(__file__).resolve().parent
K=12;A=15;B=76
T=list(itertools.product(range(4),range(4,8),range(8,12)))
letters='0123456789ab'
def word(s):
    assert len(s)==A+B and all(c in letters for c in s)
    v=[letters.index(c)for c in s]
    return v[:A],v[A:]
def w(i,j):
    if i<K and j<K:
        if i==j:return 1
        return -int(i>j if {i,j}=={0,2} else i<j)
    if i<K:return -int(i not in T[j-K])
    if j<K:return -int(j//4!=i-K)
    return -1
edges=[(i,j,w(i,j))for i in range(A)for j in range(B)if w(i,j)]
assert len(edges)==870
def loss(a,b):return sum((a[i]==b[j])!=(v==1)for i,j,v in edges)
def h(x):return (x==0)-(x==1)
def v(x):return (x==2)-(x==3)
def g(k,a,b):
    if k=='h':return (a==b)*h(a)
    if k=='s':return h(a)*v(b)+v(a)*h(b)
    assert k=='a';return h(a)*v(b)-v(a)*h(b)
def colrow(k,a,b,t,z):
    q=K+t;row=[g(k,x,z)-g(k,x,b[q])for x in a]
    if k=='h':row+=[h(z)-h(b[q])]
    return row
def anchorrow(k,a,b):
    row=[g(k,x,y)for x in a for y in b[:K]]
    if k=='h':row+=[h(x)for x in a]+[h(y)for y in b[:K]]
    return row
def square_full(M,n,p):
    assert len(M)==n and all(len(r)==n for r in M)
    # Independent row-swapping Gaussian elimination, exact field arithmetic.
    A=[[x%p for x in r]for r in M]
    for j in range(n):
        i=next((i for i in range(j,n)if A[i][j]),None)
        assert i is not None,(j,n,p)
        A[j],A[i]=A[i],A[j]
        d=pow(A[j][j],-1,p)
        A[j]=[(x*d)%p for x in A[j]]
        for i in range(j+1,n):
            if A[i][j]:
                d=A[i][j]
                A[i][j:]=[(x-d*y)%p for x,y in zip(A[i][j:],A[j][j:])]
    assert all(A[i][i]==1 and all(x==0 for x in A[i][:i])for i in range(n))
def verify():
    D=json.loads((P/'canonical-3.json').read_text());p=D['prime'];assert p==3
    W=[word(s)for s in D['words']]
    assert len(W)==2867 and len({x for x in D['words']})==len(W)
    assert all(loss(a,b)==1 for a,b in W)
    total=0;changed=set()
    for k in ('h','a','s'):
        C=D['blocker'][k];assert len(C)==64
        n=A+(k=='h')
        for t,R in enumerate(C):
            M=[]
            for d,z in R:
                assert 0<=d<len(W) and 0<=z<K
                a,b=W[d]
                y=b.copy();y[K+t]=z
                assert loss(a,y)==1
                changed.add((d,t,z));M.append(colrow(k,a,b,t,z))
            square_full(M,n,p);total+=n
        n=A*K+(A+K if k=='h' else 0)
        square_full([anchorrow(k,*W[i])for i in D['anchor'][k]],n,p);total+=n
        print('PASS',k,'64 blocker matrices',A+(k=='h'),'and anchor matrix',n)
    print('PASS',len(W),'distinct base tight words,',len(changed),'changed one-setting words;',total,'independent integer rows over F3')
if __name__=='__main__':verify()
