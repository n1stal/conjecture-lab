import itertools as I, random, json
from collections import defaultdict
rng=random.Random(741880)
def d(a,b): return sum(x>y for x,y in zip(a,b))
def close(a,b): return min(d(a,b),d(b,a))==1
def check(words,q):
    assert len(set(words))==len(words)
    assert all(len(a)==len(words[0]) and all(0<=v<q for v in a) for a in words)
    assert all(close(a,b) for a,b in I.combinations(words,2))
    if not words:return (0,0,0)
    n=len(words[0]);byw=defaultdict(list)
    for a in words: byw[sum(a)].append(a)
    out=[];nodes=0;leaves=0
    for A in byw.values():
        x=A[0]; groups=defaultdict(list)
        for a in A:
            p=d(a,x); m=d(x,a); assert p+m<=q;groups[p,m].append(a)
        def recurse(A,J):
            nonlocal nodes,leaves
            nodes+=1
            residual=lambda a: set(i for i in range(n) if i not in J and a[i]!=x[i])
            T=sorted(residual(A[0])); r=len(T)
            p=sum(A[0][j]>x[j] for j in T);m=r-p
            assert all(len(residual(a))==r and sum(a[j]>x[j] for j in residual(a))==p for a in A)
            assert all(all(a[j]==A[0][j]!=x[j] for j in J) for a in A)
            assert all(sum(a)==sum(x) for a in A)
            if r<=1:
                assert all(d(a,b)==d(b,a)==1 for a,b in I.combinations(A,2))
                leaves+=1;return [A]
            assert all(residual(a)&residual(b) for a,b in I.combinations(A,2))
            G=defaultdict(list)
            for a in A:
                j=next(j for j in T if j in residual(a)); G[j,a[j]].append(a)
            assert len(G)<=r*(q-1)
            assert sum(map(len,G.values()))==len(A)
            return [leaf for (j,v),B in G.items() for leaf in recurse(B,J|{j})]
        L=[leaf for group in groups.values() for leaf in recurse(group,set())]
        assert sorted(a for leaf in L for a in leaf)==sorted(A)
        assert len(L)<=(q+1)**2*(q*(q-1))**q
        out.extend(max(L,key=len))
    h=max(1,q-2); byres=defaultdict(list)
    for a in out:byres[sum(a)%h].append(a)
    chosen=sorted(max(byres.values(),key=len),key=sum)
    for i,a in enumerate(chosen):
        for j,b in enumerate(chosen):
            v=sum((a[k]==t)*(b[k]<t) for k in range(n) for t in range(1,q))
            assert v==d(a,b)
            if i<j: assert v==1
            if i==j: assert v==0
    assert len(chosen)<=(q-1)*n+1
    assert len(out)*(q+1)**2*(q*(q-1))**q>=len(words)
    assert len(chosen)*h>=len(out)
    assert len(words)<=h*(q+1)**2*(q*(q-1))**q*len(chosen)
    return nodes,leaves,len(chosen)
counts=defaultdict(int)
def record(F,q,kind):
    N,L,S=check(F,q); counts['families']+=1;counts[kind]+=1
    counts['words']+=len(F);counts['pairs']+=len(F)*(len(F)-1)//2
    counts['recursion_nodes']+=N;counts['leaves']+=L;counts['matrix_entries']+=S*S
for q,n in [(2,5),(3,3),(4,2)]:
    V=list(I.product(range(q),repeat=n))
    def enum(F,tail):
        if F: record(F,q,'exhaustive_cliques')
        for i,v in enumerate(tail): enum(F+[v],[u for u in tail[i+1:] if close(u,v)])
    enum([],V)
for q,n in [(2,8),(3,5),(4,4),(5,4),(6,3)]:
    V=list(I.product(range(q),repeat=n))
    for _ in range(300):
        rng.shuffle(V);F=[]
        for a in V:
            if all(close(a,b) for b in F):F.append(a)
        rng.shuffle(F);record(F,q,'greedy_cliques')
for q in range(2,13):
    for n in (2,3,7,18):
        F=[]
        for i in range(1,n):
            for h in range(1,q):
                a=[0]*n;a[0]=q-h;a[i]=h;F.append(tuple(a))
        rng.shuffle(F);record(F,q,'linear_construction')
print(json.dumps(dict(counts),sort_keys=True))
