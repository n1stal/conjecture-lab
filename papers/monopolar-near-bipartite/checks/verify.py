from itertools import product, combinations
from random import Random

def cnf_graph(n, edges):
    g=[set() for _ in range(n)]
    for u,v in edges: g[u].add(v);g[v].add(u)
    clauses=[(u+1,v+1) for u,v in edges]  # 1=cluster/blue, no independent edge
    for v in range(n):
        for u,w in combinations(g[v],2):
            if w not in g[u]:clauses.append((-u-1,-v-1,-w-1))
    return clauses,g

def solve(clauses):
    def dpll(cs):
        while any(len(c)==1 for c in cs):
            l=next(c[0] for c in cs if len(c)==1)
            cs=[tuple(x for x in c if x!=-l) for c in cs if l not in c]
            if () in cs:return False
        if not cs:return True
        if () in cs:return False
        c=min(cs,key=len)
        l=c[0]
        return dpll(cs+[(l,)]) or dpll(cs+[(-l,)])
    return dpll(clauses)

def gate_truth():
    for a,b,o in product((0,1),repeat=3):
        for typ in ('OR','AND'):
            # gate vertices center=0, leaves=1/2; blue values given by block shore
            B=(o,1-a,1-b) if typ=='OR' else (1-o,a,b)
            C=[(1,2),(1,3),(-1,-2,-3)]
            ok=all(any(B[abs(x)-1]==(x>0) for x in c) for c in C)
            exp=o==((a or b) if typ=='OR' else (a and b))
            assert ok==exp
    # force-red bowtie
    C,_=cnf_graph(5,[(0,1),(0,2),(1,2),(0,3),(0,4),(3,4)])
    assert solve(C+[(-1,)]) and not solve(C+[(1,)])
    for k in range(2,7):
        C,_=cnf_graph(2*k,[(u,v) for u in range(k) for v in range(k,2*k)])
        valid=[z for z in product((0,1),repeat=2*k) if all(any(z[abs(x)-1]==(x>0) for x in c) for c in C)]
        assert valid==[(0,)*k+(1,)*k,(1,)*k+(0,)*k]

def construct(formula,nvar):
    count=0;port={};gates=[];pins=[]
    def signal():
        nonlocal count
        count+=1;port[count]=[0,0];return count
    def terminal(s,t):
        v=(s,t,port[s][t]);port[s][t]+=1;return v
    def gate(typ,o,a,b):
        t=0 if typ=='OR' else 1
        gates.append((terminal(o,t),terminal(a,1-t)))
        gates.append((gates[-1][0],terminal(b,1-t)))
    one=signal();zero=signal()
    pins.extend((terminal(one,0),terminal(zero,1)))
    x=[signal() for _ in range(nvar)];nx=[signal() for _ in range(nvar)]
    for a,b in zip(x,nx):
        gate('OR',one,a,b);gate('AND',zero,a,b)
    for clause in formula:
        a,b,c=[x[abs(z)-1] if z>0 else nx[abs(z)-1] for z in clause]
        d=signal();gate('OR',d,a,b);gate('OR',one,d,c)
    vertices=[];E=[]
    for s,(nl,nr) in port.items():
        k=max(2,nl,nr)
        for t in (0,1):vertices.extend((s,t,j) for j in range(k))
        E.extend(((s,0,i),(s,1,j)) for i in range(k) for j in range(k))
    E.extend(gates)
    # all base edges preserve declared bipartition including gate edges
    assert all(u[1]!=v[1] for u,v in E)
    idx={v:i for i,v in enumerate(vertices)};n=len(vertices)
    es=[tuple(sorted((idx[u],idx[v]))) for u,v in E]
    assert len(set(es))==len(es)
    p=[idx[v] for v in pins]
    # shared force-independent apex + two disjoint triangles
    es.extend([(n,v) for v in p]+[(n,n+1),(n,n+2),(n+1,n+2),(n,n+3),(n,n+4),(n+3,n+4)])
    return n+5,es,n

def main():
    gate_truth();print('local gate tuples 16, block sizes 2..6, bowtie verified')
    rng=Random(317);cases=0;sat=0
    # Up to 30 deterministic 3-occurrence clauses, random formulas with repeats, and a guaranteed UNSAT case.
    for nvar in (1,2,3,4):
        choices=list(product(tuple(range(1,nvar+1))+tuple(range(-nvar,0)),repeat=3))
        Fs=[(c,) for c in choices[:min(len(choices),30)]]
        Fs += [tuple(rng.choice(choices) for _ in range(rng.randrange(1,11))) for _ in range(80)]
        Fs += [((1,1,1),(-1,-1,-1))]
        for F in Fs:
            expected=any(all(any(z[abs(x)-1]==(x>0) for x in c) for c in F) for z in product((False,True),repeat=nvar))
            n,E,r=construct(F,nvar);C,g=cnf_graph(n,E)
            assert solve(C)==expected,(F,expected)
            # triangle ensures OCT >=1; independent BFS confirms deletion exactly one suffices.
            col={}
            for v in range(n):
                if v==r or v in col:continue
                col[v]=0;todo=[v]
                while todo:
                    u=todo.pop()
                    for w in g[u]-{r}:
                        if w not in col:col[w]=1-col[u];todo.append(w)
                        else:assert col[w]!=col[u]
            assert r+1 in g[r+2] and {r+1,r+2}<=g[r]
            cases+=1;sat+=expected
    print('full graph CNF DPLL cases',cases,'SAT',sat,'UNSAT',cases-sat)
if __name__=='__main__':main()
