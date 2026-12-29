#!/usr/bin/env python3
"""Independent integer controls for the ordinary-domination identities."""
from itertools import product
from heapq import heapify, heappop, heappush


def add(a,b):
    c=[0]*max(len(a),len(b))
    for k,x in enumerate(a): c[k]+=x
    for k,y in enumerate(b): c[k]+=y
    return c


def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for k,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                c[k+j]+=x*y
    return c


def minus(a,b):
    return add(a,[-x for x in b])


def joined(g):
    def states(v,p):
        U, W, V = [1], [1], [1]
        for u in g[v]:
            if u==p: continue
            A,B,C=states(u,v)
            U=mul(U,add(add(A,B),C))
            W=mul(W,add(A,B))
            V=mul(V,B)
        return [0]+U,minus(W,V),V
    a,b,c=states(0,-1)
    return add(a,b)


def brute(g):
    n=len(g)
    out=[0]*(n+1)
    masks=[(1<<i)|sum(1<<j for j in g[i]) for i in range(n)]
    for s in range(1,1<<n):
        if all(s&b for b in masks): out[s.bit_count()]+=1
    return out


def adj(n,edges):
    g=[[] for _ in range(n)]
    for i,j in edges:
        g[i].append(j);g[j].append(i)
    return g


def trees(n):
    if n==1:
        yield [[]]
        return
    for seq in product(range(n),repeat=n-2):
        rem=[1]*n
        for v in seq: rem[v]+=1
        leaves=[i for i in range(n) if rem[i]==1]
        heapify(leaves)
        edges=[]
        for v in seq:
            u=heappop(leaves)
            edges.append((u,v))
            rem[v]-=1
            if rem[v]==1:heappush(leaves,v)
        edges.append(tuple(leaves))
        yield adj(n,edges)


def diam(g):
    best=0
    for start in range(len(g)):
        queue=[(start,-1,0)]
        for u,p,d in queue:
            best=max(best,d)
            queue.extend((v,u,d+1) for v in g[u] if v!=p)
    return best


def gauss_scaled(poly,x,y,d):
    # d**degree * poly((x+iy)/d); no floating-point arithmetic.
    a,b,p=0,0,1
    for k in reversed(poly):
        a,b=a*x-b*y+k*p,a*y+b*x
        p*=d
    return a,b


def hub_fixture():
    edges=[];n=1
    def child(p):
        nonlocal n
        i=n;n+=1;edges.append((p,i));return i
    child(0);child(0)
    for s,k,m in [(1,3,1),(2,1,16)]:
        for i in range(m):
            b=child(0)
            for j in range(k):
                star=child(b)
                for _ in range(s):child(star)
    return adj(n,edges)


def check():
    count=punc=0
    qs=[(-1,0,10),(1,0,10),(0,1,10),(2,2,30),(-2,3,40),(1,-1,100)]
    for n in range(1,7):
        for g in trees(n):
            dp=joined(g);literal=brute(g)
            assert dp[:n+1]==literal and not any(dp[n+1:])
            count+=1
            for x,y,d in qs:
                assert 0<100*(x*x+y*y)<=d*d
                assert gauss_scaled(literal,x,y,d)!=(0,0)
                punc+=1
    assert (count,punc)==(1442,8652)
    print(f'{count} labelled tree polynomials agree with direct subset enumeration; {punc} punctured-disk controls nonzero.')
    g=hub_fixture();assert len(g)==74 and diam(g)==6
    pol=joined(g)[:75]
    left=gauss_scaled(pol,-1,0,10)[0]
    right=gauss_scaled(pol,-9,0,100)[0]
    assert left*right<0
    print('74-vertex diameter-six example: strict opposite signs at -1/10 and -9/100.')
    edges=[(u,v) for u,ns in enumerate(g) for v in ns if u<v]
    ext=adj(76,edges+[(4,74),(74,75)])
    assert diam(ext)==7 and joined(ext)[:77]==mul(pol,[0,2,1])
    wrong=adj(76,edges+[(3,74),(74,75)])
    assert joined(wrong)[:77]!=mul(pol,[0,2,1])
    print('Bridge between supports preserves the product with the K2 polynomial; a nonsupport control fails the identity.')
    print('PASS')

if __name__=='__main__':check()
