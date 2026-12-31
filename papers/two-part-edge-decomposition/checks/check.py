#!/usr/bin/env python3
"""Finite checks for the anchored F-edge-decomposition reduction.

The actual constant maximal-2-F core is deliberately not constructed. Its
universal consequence (no mono exterior path between distinct anchors) is
checked directly. The mathematical proof, not these tests, supplies the core
and establishes NP-hardness for every permitted F.
"""
from collections import defaultdict, Counter
from itertools import product, combinations
from random import Random

def edge(u,v):
    assert u!=v
    return tuple(sorted((u,v)))
def no_two_anchors(edges,cols,anchors):
    for k in (0,1):
        p={}
        def root(v):
            p.setdefault(v,v)
            while p[v]!=v:
                p[v]=p[p[v]];v=p[v]
            return v
        for (u,v),c in zip(edges,cols):
            if c==k:p[root(u)]=root(v)
        seen=set()
        for a in anchors:
            x=root(a)
            if x in seen:return False
            seen.add(x)
    return True

def local():
    # labels are 0..4, gadget vertices 5..8
    a,b,e,c,d=0,1,2,3,4
    I,O,z,W=5,6,7,8
    es=[edge(*x) for x in [(I,a),(I,b),(O,a),(O,e),(z,c),(W,c),(W,d),(I,z),(O,z),(z,W)]]
    ok=0
    for cs in product((0,1),repeat=len(es)):
        if not no_two_anchors(es,cs,range(5)):continue
        ok+=1
        assert cs[0]==cs[2]==cs[7]==cs[8]
        assert cs[4]==cs[5]==cs[9]==1-cs[0]
        assert cs[1]==cs[3]==1-cs[0] and cs[6]==cs[0]
    assert ok==2
    print('fanout: 1024 raw assignments,',ok,'anchor-feasible, exact relation PASS')
    es=[edge(*x) for x in [(3,0),(3,1),(4,1),(4,2),(3,4)]]
    ok=0
    for cs in product((0,1),repeat=len(es)):
        if not no_two_anchors(es,cs,range(3)):continue
        ok+=1
        assert cs[1]==cs[2]==cs[4]==1-cs[0]==1-cs[3]
    assert ok==2
    print('wire: 32 raw assignments,',ok,'anchor-feasible PASS')
    # tip x and y have A=0 in color 0, distinct B=1,C=2 in color 1.
    es=[edge(*x) for x in [(3,0),(3,1),(4,0),(4,2),(5,3),(5,4)]]
    ok=0
    for rest in product((0,1),repeat=2):
        cs=(0,1,0,1)+rest
        if not no_two_anchors(es,cs,range(3)):continue
        ok+=1
        assert 0 in rest
    assert ok==3 and no_two_anchors(es,(0,1,0,1,0,0),range(3))
    print('tip: 4 choices with fixed spokes,',ok,'anchor-feasible PASS')
    # Tip A links to anchor 0, tip B links to distinct anchor 1 in color 0.
    # These direct links abstract already proven exterior paths, not added edges.
    es=[(0,2),(1,3),(2,3),(2,4),(3,4)]
    ok=0
    for rest in product((0,1),repeat=3):
        cs=(0,0)+rest
        if not no_two_anchors(es,cs,(0,1)):continue
        ok+=1
        assert rest[0]==1 and 1 in rest[1:]
    assert ok==3
    print('central triangle: 8 choices,',ok,'anchor-feasible PASS')
    # All distinct signal pairs, all target ordered pairs and parity; verify the
    # 4- or 5-step label transport based only on local inequality constraints.
    n=8;cnt=0
    for i,j in product(range(n),repeat=2):
     if i==j:continue
     for u,v in product(range(n),repeat=2):
      if u==v:continue
      for parity in (0,1):
        middle=[x for x in range(n) if x not in (i,j,u,v)][:2+parity]
        walk=middle+[u,v]
        assert len(walk)%2==parity and len(walk)==4+parity
        a,b=i,j
        for w in walk:
            assert w!=a and w!=b
            a,b=b,w
        assert (a,b)==(u,v)
        cnt+=1
    print('wire terminal labels and parity:',cnt,'PASS')

class Model:
    def __init__(self,clauses,R,a,b):
        self.clauses=clauses;self.R=R;self.a=a;self.b=b
        self.rverts=max(max(e) for e in R)+1
        assert edge(a,b) not in set(R)
        # 4 literals as in Bibrowski–Masařík. |R| vertices, 3 intermediate
        # start tips, 4 auxiliary tips. Eight spare labels include B,C.
        self.P=self.rverts+7+8
        self.n=self.P
        self.E={}
        self.blocks=[]
        self.demands=defaultdict(list)
        self.clauseR=[];self.clauseTri=[]
        self.tipA={}
        for clause in clauses:
            assert len(clause)==4 and len(set(clause))==4
            rt=[self.v() for _ in range(self.rverts)]
            start=[rt[a]]+[self.v() for _ in range(3)]+[rt[b]]
            aux=[self.v() for _ in range(4)]
            for j,u in enumerate(rt):self.tip(u,clause[0],j)
            for i,u in enumerate(start[1:-1],1):
                self.tip(u,clause[i],self.rverts+i-1)
            for i,u in enumerate(aux):self.tip(u,clause[i],self.rverts+3+i)
            assert len(set(rt+start[1:-1]+aux))==self.rverts+7
            rs=[edge(rt[u],rt[v]) for u,v in R]
            for u,v in rs:self.add(u,v,clause[0],0)
            self.blocks.append(set(rs))
            self.clauseR.append((rt,rs))
            triples=[]
            for i,var in enumerate(clause):
                tri=(start[i],aux[i],start[i+1])
                assert self.tipA[tri[0]]!=self.tipA[tri[1]]
                self.cycle(tri,var,0);triples.append(tri)
            self.clauseTri.append(triples)
        # Build fanout/wires from known relative colors, not any truth valuation.
        for var,ds in sorted(self.demands.items()):
            root=self.node(self.P-2,self.P-1,var,0)
            leaves=[root]
            while len(leaves)<2*len(ds):
                leaf=leaves.pop(0)
                leaves.extend(self.fan(leaf,var))
            for j,(w,A) in enumerate(ds):
                B,C=self.P-2,self.P-1
                assert A not in (B,C)
                x=self.transport(leaves[2*j],var,B,A,1)
                y=self.transport(leaves[2*j+1],var,C,A,1)
                self.add(x[0],w,var,1);self.add(y[0],w,var,1)
                self.blocks.append({edge(A,x[0]),edge(x[0],w),edge(w,y[0]),edge(y[0],A)})
    def v(self):
        q=self.n;self.n+=1;return q
    def add(self,u,v,var,k):
        e=edge(u,v)
        assert e not in self.E,(e,self.E.get(e))
        self.E[e]=(var,k)
    def cycle(self,vs,var,k):
        es={edge(vs[i],vs[(i+1)%len(vs)]) for i in range(len(vs))}
        for u,v in es:self.add(u,v,var,k)
        self.blocks.append(es)
    def tip(self,w,var,A):
        assert w not in self.tipA
        self.tipA[w]=A;self.demands[var].append((w,A))
    def node(self,used,free,var,k):
        """Returns (vertex, used label, free label, free color relative to root)."""
        assert used!=free
        v=self.v();self.add(v,used,var,1-k);self.add(v,free,var,k)
        return v,used,free,k
    def wire(self,I,var,e):
        v,b,a,k=I
        assert e not in (a,b)
        O=self.node(a,e,var,1-k)
        self.add(v,O[0],var,k)
        self.blocks.append({edge(a,v),edge(v,O[0]),edge(O[0],a)})
        return O
    def fan(self,I,var):
        v,b,a,k=I
        e,c,d=[x for x in range(self.P) if x not in (a,b)][:3]
        assert len(set((a,b,e,c,d)))==5
        O=self.node(a,e,var,1-k)
        W=self.node(c,d,var,k)
        z=self.v();self.add(z,c,var,1-k)
        self.add(v,z,var,k);self.add(O[0],z,var,k);self.add(z,W[0],var,1-k)
        self.blocks.append({edge(a,v),edge(v,z),edge(z,O[0]),edge(O[0],a)})
        self.blocks.append({edge(c,z),edge(z,W[0]),edge(W[0],c)})
        return O,W
    def transport(self,I,var,B,A,k):
        _,used,free,rel=I
        parity=k^rel
        chosen=[x for x in range(self.P) if x not in (used,free,B,A)][:2+parity]
        assert len(chosen)==2+parity
        for w in chosen+[B,A]:
            I=self.wire(I,var,w)
        assert I[1:]==(B,A,k)
        return I
    def colors(self,assignment):
        return {e:assignment[var]^rel for e,(var,rel) in self.E.items()}

def blocks(vertices,edges):
    adj=defaultdict(list)
    for u,v in edges:adj[u].append(v);adj[v].append(u)
    times={};low={};stack=[];ans=[]
    def visit(u,parent=None):
        times[u]=low[u]=len(times)
        for v in adj[u]:
            if v==parent:continue
            if v not in times:
                stack.append(edge(u,v));visit(v,u);low[u]=min(low[u],low[v])
                if low[v]>=times[u]:
                    b=set()
                    while True:
                        x=stack.pop();b.add(x)
                        if x==edge(u,v):break
                    ans.append(b)
            elif times[v]<times[u]:
                stack.append(edge(u,v));low[u]=min(low[u],times[v])
    for u in vertices:
        if u not in times:visit(u)
    assert not stack
    return ans
def valid_completeness(model,cs):
    if not no_two_anchors(list(cs),list(cs.values()),range(model.P)):return False,'anchors'
    block_idx=defaultdict(list)
    for i,B in enumerate(model.blocks):
        for e in B:block_idx[e].append(i)
    for k in (0,1):
        E=[e for e,c in cs.items() if c==k]
        for B in blocks(range(model.n),E):
            if len(B)==1:continue
            first=next(iter(B))
            if not any(B<=model.blocks[i] for i in block_idx[first]):
                return False,('cross-block',len(B))
    return True,'PASS'
def full():
    # Example maximal R graphs for classes containing C4:
    # C4 for cactus; diamond for outerplanar; K5 minus edge for planar.
    # These checks only certify block-gluing, not planarity or generic maximality.
    Rs=[([(0,1),(1,2),(2,3),(0,3)],0,2),
        ([e for e in combinations(range(4),2) if e!=(0,2)],0,2),
        ([e for e in combinations(range(5),2) if e!=(0,2)],0,2)]
    forms=[[(0,1,2,3)],[(0,1,2,3),(0,2,4,5)],[(0,1,2,3),(3,2,1,0),(4,5,0,1)]]
    rng=Random(20261231)
    for _ in range(5):forms.append([tuple(rng.sample(range(6),4)) for i in range(5)])
    stats=Counter()
    for R,a,b in Rs:
     for clauses in forms:
        model=Model(clauses,R,a,b)
        variables=sorted(set(x for cl in clauses for x in cl))
        stats['models']+=1;stats['vertices']+=model.n;stats['edges']+=len(model.E)
        for assignment in product((0,1),repeat=len(variables)):
            asn=dict(zip(variables,assignment))
            satisfied=all(len({asn[v] for v in cl})==2 for cl in clauses)
            cs=model.colors(asn)
            ok,why=valid_completeness(model,cs)
            if satisfied:
                assert ok,(clauses,R,asn,why)
                stats['satisfying']+=1
            else:
                # An unsatisfied clause has a monochromatic copy of R plus a
                # direct, distinct interior clause path between missing-edge endpoints.
                witness=False
                for cl,(rt,rs),tris in zip(clauses,model.clauseR,model.clauseTri):
                    if len({asn[v] for v in cl})==1:
                        c=asn[cl[0]]
                        path=[tris[0][0]]+[tri[2] for tri in tris]
                        assert path[0]==rt[a] and path[-1]==rt[b]
                        assert len(path)==len(set(path)) and not set(path[1:-1])&set(rt)
                        assert all(cs[e]==c for e in rs)
                        assert all(cs[edge(u,v)]==c for u,v in zip(path,path[1:]))
                        witness=True;break
                assert witness
                stats['unsatisfied']+=1
    print('full canonical-coloring block validation:',dict(stats))
if __name__=='__main__':
    local();full()
