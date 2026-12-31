from itertools import product,combinations
def spec(n,edges):
    adj=[0]*n
    for u,v in edges: adj[u]|=1<<v;adj[v]|=1<<u
    out=set()
    for S in range(1<<n):
        dominated=S;good=True
        for u in range(n):
            if (S>>u)&1:
                if adj[u]&S:good=False;break
                dominated |= adj[u]
        if good and dominated==(1<<n)-1:out.add(S.bit_count())
    return out
count=sat=0
for n in range(1,4):
    clauses=[tuple(2*i+(a==1) for i,a in enumerate(seq) if a) for seq in product((-1,0,1),repeat=n)]
    for m in range(1,4):
        for cs in combinations(clauses,m):
            is_sat=any(all(any((assignment>>(v//2)&1)==v%2 for v in c) for c in cs) for assignment in range(1<<n))
            E=[(2*i,2*i+1) for i in range(n)]+list(combinations(range(2*n,2*n+m),2))+[(v,2*n+j) for j,c in enumerate(cs) for v in c]
            assert spec(2*n+m,E)==({n,n+1} if is_sat else {n+1})
            count+=1;sat+=is_sat
print('formula cases',count,'SAT',sat,'UNSAT',count-sat)
qtests=0
for q in range(31):
    w=[j+1 if j%2 else j-1 for j in range(1,2*q+2)]
    for s in range(2*q+2):
        B=2*q+2; z={B}|{B-u for u in w[:s]}
        assert (len(z)==max(z)-min(z)+1)==(s%2==0)
        qtests+=1
print('parity prefix cases',qtests)
