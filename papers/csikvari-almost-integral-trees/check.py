"""Exact verifier. Python 3 standard library only. Matching-polynomial DP for a forest."""
from fractions import Fraction
def plus(p,q):
    a=p[:]+[0]*max(0,len(q)-len(p)); 
    for i,b in enumerate(q): a[i]+=b
    return a
def mul(p,q):
    out=[0]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q): out[i+j]+=a*b
    return out
def matching(tree):
    g=[[] for _ in range(1+len(tree))]
    for a,b in tree: g[a].append(b);g[b].append(a)
    def rec(v,w):
        avail,used=[1],[0]
        for j in g[v]:
            if j==w: continue
            free,total=rec(j,v)
            used=plus(mul(used,total),[0]+mul(avail,free))
            avail=mul(avail,total)
        return avail,plus(avail,used)
    c=rec(0,-1)[1]
    while c[-1]==0:c.pop()
    return c
def canonical(rs):
    A=[0];B=list(range(1,rs[0]+1)); edges=[(0,j) for j in B]
    for r in rs[1:]:
        C=A[:]
        for v in B:
            for _ in range(r):
                u=1+len(edges)
                edges.append((v,u));C.append(u)
        A,B=B,C
    return edges
def pad(seed,D):
    edges=[];n=len(seed)+1;deg=[0]*n;m=n
    for v,w in seed:
        edges.extend([(v,m),(w,m)]);m+=1;deg[v]+=1;deg[w]+=1
    for v in range(n):
        for _ in range(D-deg[v]):edges.append((v,m));m+=1
    return edges
def roots(q):
    # For bipartite trees the matching GF is product over positives (1+lambda^2 x).
    q=q[:]; rad=[]
    for a in range(1,1+sum(q[1:2])):
        while len(q)>1:
            out=[q[0]]
            for v in q[1:-1]:out.append(v-a*out[-1])
            if a*out[-1]!=q[-1]:break
            rad.append(a);q=out
    assert q==[1]
    return rad
star=[(0,j) for j in range(1,5)]
C=canonical([2,2,2]);L=pad(star,4)
for name,edges in [('canonical',C),('larger',L)]:
    f=matching(edges);rad=roots(f)
    print(name,len(edges)+1,f,rad);assert set(rad)=={2,4,6}
assert (len(C)+1,len(L)+1)==(17,21)
def uniform(D):
    seed=[(0,1),(1,2)]; T=[(0,3),(3,1),(1,4),(4,2)];m=5
    for v,leaves in [(0,D-1),(1,D-3),(2,D-1)]:
        for i in range(leaves): T.append((v,m));m+=1
    return T
for b in range(3,24):
    assert roots(matching(uniform(b)))==[b-2,b,b+1]
assert roots(matching([(i,i+1) for i in range(4)]))==[1,3]
def order(rs):
    a,b=0,1
    for r in rs:a,b=b,r*b+a
    return a+b
for k in range(1,51):
    d=4*k*k+1; g=order([4*(2*j-1) for j in range(k,0,-1)])
    n=d*g+1; c=order([2]*(2*k)+[d-2*k]);assert c<=(d+1)*9**k
    if k in [1,3,7,10,20,50]: print('k=',k,'alternative/canonical=',Fraction(n,c))
print("PASS")
