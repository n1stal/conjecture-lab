"""Reproducible small-graph diagnostics, not the proof.
The main algorithm uses van Rooij--Wilf's odd-triangle line-graph criterion.
An unrestricted partition oracle independently uses a Krausz exact edge
clique partition search instead of that criterion.
Standard library only. Python 3.10+.
"""
from functools import lru_cache
from itertools import combinations
import random

def adjacency(n, edges):
    A=[0]*n
    for u,v in edges:
        assert 0<=u<v<n
        A[u] |= 1<<v
        A[v] |= 1<<u
    return tuple(A)

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b

def edges(A):
    return [(u,v) for u in range(len(A)) for v in bits(A[u]) if u<v]

def clique(A, vertices):
    V=sum(1<<v for v in vertices)
    return all((V&~(1<<v)&~A[v])==0 for v in vertices)

def partitions(vertices, k):
    """Enumerate all unlabeled partitions, at most k nonempty classes."""
    vertices=tuple(vertices)
    C=[]
    def visit(i):
        if i==len(vertices):
            yield tuple(tuple(c) for c in C)
            return
        v=vertices[i]
        for c in C:
            c.append(v)
            yield from visit(i+1)
            c.pop()
        if len(C)<k:
            C.append([v])
            yield from visit(i+1)
            C.pop()
    yield from visit(0)

def filtered(A,P):
    """Exact graph partition criterion, original graph not residual."""
    if not all(clique(A,c) for c in P):
        return None
    B=list(A)
    for c in P:
        S=sum(1<<u for u in c)
        for u in c:
            B[u]&=~S
    return tuple(B)

@lru_cache(maxsize=None)
def line_odd_triangle(A):
    """Van Rooij--Wilf criterion as stated in LP Theorem 1(C)."""
    n=len(A)
    for u in range(n):
        for a,b,c in combinations(bits(A[u]),3):
            if not ((A[a]>>b&1) or (A[a]>>c&1) or (A[b]>>c&1)):
                return False
    odd=[]
    for a,b,c in combinations(range(n),3):
        if (A[a]>>b&1) and (A[a]>>c&1) and (A[b]>>c&1):
            t=(1<<a)|(1<<b)|(1<<c)
            if any((A[x]&t).bit_count()%2 for x in range(n) if not(t>>x&1)):
                odd.append(t)
    for t,s in combinations(odd,2):
        if (t&s).bit_count()==2 and not clique(A,tuple(bits(t|s))):
            return False
    return True

@lru_cache(maxsize=None)
def line_krausz(A):
    """Independent exact criterion: each edge belongs to exactly one chosen
    clique and each vertex to at most two chosen cliques. Backtrack; only
    intended for small instances."""
    n=len(A)
    E=edges(A)
    index={e:i for i,e in enumerate(E)}
    containing=[[] for _ in E]
    for size in range(2,n+1):
        for c in combinations(range(n),size):
            if clique(A,c):
                emask=sum(1<<index[e] for e in combinations(c,2))
                for i in bits(emask):
                    containing[i].append((c,emask))
    def solve(left,counts):
        if not left:
            return True
        i=(left&-left).bit_length()-1
        for c,s in containing[i]:
            if s&left != s or any(counts[v]>=2 for v in c):
                continue
            new=list(counts)
            for v in c:new[v]+=1
            if solve(left^s,new):return True
        return False
    return solve((1<<len(E))-1,[0]*n)

def relation(A,R,j):
    S=sum(1<<v for v in R)
    closed={v:(A[v]|(1<<v))&S for v in R}
    D={v:[] for v in R}
    for u,v in combinations(R,2):
        if A[u]>>v&1 and (closed[u]&closed[v]).bit_count()>=j+4:
            D[u].append(v);D[v].append(u)
    components=[]
    unseen=set(R)
    while unseen:
        v=min(unseen);unseen.remove(v)
        todo=[v];Q=[v]
        while todo:
            u=todo.pop()
            for w in D[u]:
                if w in unseen:
                    unseen.remove(w);todo.append(w);Q.append(w)
        components.append(tuple(sorted(Q)))
    return components

def algorithm(A,k,trace=None):
    k=min(k,len(A))
    R=tuple(range(len(A)));F=[];j=k
    while j:
        Q=next((Q for Q in relation(A,R,j) if len(Q)>=j+4),None)
        if Q is None:
            break
        if not clique(A,Q):
            if trace is not None:trace.append('nonclique')
            return False
        F.append(Q);q=set(Q)
        R=tuple(v for v in R if v not in q)
        j-=1
        if trace is not None:trace.append(('forced',Q))
    if len(R)>j*(j+3):
        if trace is not None:trace.append('size rejection')
        return False
    for P in partitions(R,j):
        B=filtered(A,tuple(F)+P)
        if B is not None and line_odd_triangle(B):
            if trace is not None:trace.append('accept')
            return True
    if trace is not None:trace.append('final rejection')
    return False

def oracle(A,k):
    for P in partitions(range(len(A)),k):
        B=filtered(A,P)
        if B is not None and line_krausz(B):
            return True
    return False

def colorline(root):
    """Root as list of (u,v,color), check simple/proper, produce color-line."""
    allpairs=set()
    bycolor={}
    for u,v,c in root:
        assert u!=v
        e=frozenset((u,v))
        assert e not in allpairs
        allpairs.add(e)
        assert not(bycolor.get(c,set())&e)
        bycolor.setdefault(c,set()).update(e)
    return adjacency(len(root),[(i,j) for i,j in combinations(range(len(root)),2)
                                if root[i][2]==root[j][2] or
                                set(root[i][:2])&set(root[j][:2])])

def check_discriminator(A,root,k):
    colors=[t[2] for t in root]
    count=0
    for u,v in edges(A):
        if colors[u]!=colors[v]:
            count+=1
            assert ((A[u]|1<<u)&(A[v]|1<<v)).bit_count()<=k+3
    for Q in relation(A,tuple(range(len(A))),k):
        assert len({colors[v] for v in Q})==1
        if len(Q)>=k+4:
            assert set(Q)=={v for v,c in enumerate(colors) if c==colors[Q[0]]}
    return count

def random_root(rng,k,nv,sizes):
    used=set();root=[]
    for c,want in enumerate(sizes):
        free=list(range(nv));rng.shuffle(free)
        made=0
        while made<want and len(free)>=2:
            u=free.pop()
            possibilities=[v for v in free if tuple(sorted((u,v))) not in used]
            if not possibilities:continue
            v=rng.choice(possibilities);free.remove(v)
            e=tuple(sorted((u,v)));used.add(e)
            root.append((*e,c));made+=1
    return root

if __name__=='__main__':
    rng=random.Random(8261511025)
    graphs=queries=yes=0
    for n in range(0,6):
        E=list(combinations(range(n),2))
        for mask in range(1<<len(E)):
            A=adjacency(n,[e for i,e in enumerate(E) if mask>>i&1]);graphs+=1
            assert line_odd_triangle(A)==line_krausz(A)
            for k in range(n+2):
                got=algorithm(A,k);expected=oracle(A,k)
                assert got==expected,(n,mask,k)
                queries+=1;yes+=got
    for n in range(6,9):
        E=list(combinations(range(n),2))
        for _ in range(120):
            p=rng.choice([.2,.35,.5,.65,.8])
            A=adjacency(n,[e for e in E if rng.random()<p]);graphs+=1
            assert line_odd_triangle(A)==line_krausz(A)
            for k in range(n+2):
                got=algorithm(A,k);expected=oracle(A,k)
                assert got==expected,(A,k)
                queries+=1;yes+=got
    print('small exhaustive/random graphs',graphs,'queries',queries,'YES',yes,'NO',queries-yes)
    # Large generated positive roots; all but at most one class deliberately
    # large, so tests exercise the forced extraction before a small residual.
    checked=forced=incidencepairs=0
    for k in range(1,7):
        for _ in range(60):
            sizes=[k+4+rng.randrange(3)]*(k-1)+[rng.randrange(1,k+3)]
            rng.shuffle(sizes)
            root=random_root(rng,k,2*(k+9),sizes)
            A=colorline(root)
            incidencepairs+=check_discriminator(A,root,k)
            trace=[]
            assert algorithm(A,k,trace),(k,sizes,A)
            checked+=1
            forced+=sum(isinstance(t,tuple) and t[0]=='forced' for t in trace)
    print('valid generated colored roots',checked,'forced removals',forced,
          'different-color adjacent pairs checked',incidencepairs)
    # Sharpness of the common-neighborhood inequality at k >= 3.
    for k in range(3,8):
        root=[(0,1,0),(0,2,1)]+[(0,i+3,i) for i in range(2,k)]
        root += [(1,2,2),(2,k+4,0),(1,k+5,1)]
        A=colorline(root)
        assert ((A[0]|1)&(A[1]|2)).bit_count()==k+3
        check_discriminator(A,root,k)
    print('tight discriminator examples',5)
    # Negative forced and residual controls, including induced K1,4.
    for k in range(2,7):
        n=k+5+5
        E=list(combinations(range(k+5),2))
        E += [(k+5,k+5+i) for i in range(1,5)]
        A=adjacency(n,E);trace=[]
        assert not algorithm(A,k,trace)
        assert any(isinstance(t,tuple) and t[0]=='forced' for t in trace)
    # Final-partition test matters: a large clique with a vertex adjacent to
    # three of its members is not proper two-color-line (the induced K1,4
    # argument is not used here; at most two incident matching edges).
    A=adjacency(8,list(combinations(range(7),2))+[(i,7) for i in range(3)])
    trace=[]
    assert not algorithm(A,2,trace)
    assert trace[-1]=='final rejection' and any(isinstance(t,tuple) for t in trace)
    print('negative forced controls',6)
    print('PASS')
