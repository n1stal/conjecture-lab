"""Generate explicit graph and replay constructive certificates (standard library).
The lower bound is proved in paper.tex; no giant SAT solve is relied on.
"""
from itertools import combinations
from collections import Counter
import json, random, hashlib

def make(s):
    # core (r,c,t), t=0 means y, 1 x, 2 w.
    N=3*s*s
    core=lambda r,c,t:3*(r*s+c)+t
    V=[('core',r,c,t) for r in range(s) for c in range(s) for t in range(3)]
    O=[set(),set()] # ordered color orientations
    K=[set(),set(),set()] # three-color partition
    checks=[]
    def edge(u,v):return tuple(sorted((u,v)))
    for axis in (0,1):
        for i in range(s):
            v=lambda j,t:core(i,j,t) if axis==0 else core(j,i,t)
            order=[v(j,t)for t in range(3)for j in range(s)]
            O[axis].update(combinations(order,2))
            if axis==0:
                K[0].update(edge(u,w)for u,w in combinations(order,2))
            else:
                K[1].update(edge(u,w)for u,w in combinations(order,2)if u//3!=w//3)
            for h,j,k in combinations(range(s),3):
                a=len(V);V.append(('attach',axis,i,h,j,k,0))
                b=len(V);V.append(('attach',axis,i,h,j,k,1))
                ap=order[:j+1]
                bp=order[:h+1]
                bs=order[2*s+k:]
                O[axis].update((u,a)for u in ap)
                O[axis].update((u,b)for u in bp)
                O[axis].update((b,u)for u in bs)
                K[2].update(edge(a,u)for u in ap)
                K[2].update(edge(b,u)for u in bp+bs)
                checks.append((v(h,1),v(h,0),v(j,0),v(k,2),a,b))
    E={edge(u,v)for A in O for u,v in A}
    return V,E,O,K,checks
def test(s):
    V,E,O,K,checks=make(s)
    N=3*s*s
    n=len(V);assert n==3*s*s+4*s*len(list(combinations(range(s),3)))
    assert not(K[0]&K[1] or K[0]&K[2] or K[1]&K[2])
    assert E==K[0]|K[1]|K[2]
    adj=[set()for _ in V]
    for u,v in E:
        assert 0<=u<v<n;adj[u].add(v);adj[v].add(u)
        if u<N and v<N:
            _,r,c,_=V[u];_,r2,c2,_=V[v]
            assert r==r2 or c==c2
        else: assert u<N<=v
    # every core edge exactly and every attachment simplicial on the indicated line
    for u,v in combinations(range(N),2):
        _,r,c,_=V[u];_,r2,c2,_=V[v]
        assert (v in adj[u])==(r==r2 or c==c2)
    for v in range(N,n):
        _,axis,i,h,j,k,kind=V[v]
        def expected(u):
            _,r,c,t=V[u]; same=(r==i if axis==0 else c==i);z=c if axis==0 else r
            return same and ((t==0 and z<=(j if kind==0 else h)) or (kind==1 and t==2 and z>=k))
        assert all(u<N and expected(u) for u in adj[v])
        assert len(adj[v])==sum(expected(u)for u in range(N))
        assert all(v2 in adj[u]for u,v2 in combinations(adj[v],2))
    # explicit cover orientation transitivity checked on every length-2 path
    paths=0
    for A in O:
        assert all(u!=v and (v,u)not in A for u,v in A)
        out=[set()for _ in V];inc=[set()for _ in V]
        for u,v in A:out[u].add(v);inc[v].add(u)
        for v in range(n):
            for u in inc[v]:
                paths+=len(out[v])
                assert out[v]<=out[u]
    coreg=set(combinations(range(4),2));g=coreg|{(1,4),(2,4),(1,5),(3,5)}
    chain=[(1,2),(1,5),(1,4),(1,3),(0,3),(5,3),(2,3),(2,4),(2,0),(2,1)]
    H=g-{(0,1)}
    canon=lambda a:tuple(sorted(a))
    assert chain[0]==chain[-1][::-1]
    for a,b in zip(chain,chain[1:]):
        assert canon(a)in H and canon(b)in H
        if a[0]==b[0]:assert canon((a[1],b[1]))not in H
        else:assert a[1]==b[1] and canon((a[0],b[0]))not in H
    for W in checks:
        assert len(set(W))==6
        e={(i,j)for i,j in combinations(range(6),2)if W[j]in adj[W[i]]}
        assert e==g
    # independent finite control: after arbitrary allowed row/column bad cells,
    # discard last two good cells of each row and column; survives for s>=13.
    rng=random.Random(30172);cases=0
    if s>=13:
        for i in range(2000):
            bad={(r,c)for r in range(s)for c in rng.sample(range(s),4)}
            bad|={(r,c)for c in range(s)for r in rng.sample(range(s),4)}
            good=set((r,c)for r in range(s)for c in range(s))-bad
            assert len(good)>=s*s-8*s
            # compute discards from original good set, not sequentially
            R={v for r in range(s)for v in sorted(u for u in good if u[0]==r)[-2:]}
            C={v for c in range(s)for v in sorted(u for u in good if u[1]==c)[-2:]}
            remain=good-R-C
            assert len(remain)>=s*s-12*s
            assert all(sum(a==r and b>c for a,b in good)>=2 and sum(b==c and a>r for a,b in good)>=2 for r,c in remain)
            cases+=1
    digest=hashlib.sha256(json.dumps(sorted(E),separators=(',',':')).encode()).hexdigest()
    print(json.dumps(dict(s=s,vertices=n,core=N,edges=len(E),cover_arcs=[len(a)for a in O],partition_edges=[len(a)for a in K],transitive_paths=paths,gadgets=len(checks),implication_links=len(chain)-1,mask_controls=cases,canonical_edge_sha256=digest),sort_keys=True))
    if s==13:
        with open('graph.json','w')as f:json.dump({'s':s,'vertices':V,'edges':sorted(E),'row_arcs':sorted(O[0]),'column_arcs':sorted(O[1]),'partition':[sorted(k)for k in K]},f,separators=(',',':'))
for s in (3,7,13):test(s)
