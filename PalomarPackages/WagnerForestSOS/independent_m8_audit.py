from itertools import combinations
from collections import defaultdict, Counter
E=[(0,3),(0,6),(1,3),(1,5),(1,7),(2,3),(2,4),(2,7),(4,5),(5,6),(6,7),(0,4)]
e=1<<10;f=1<<11; N=1024
# actual simple cycle check by edges and explicit graph connectivity
def is_cycle(m):
    if not m:return False
    adj=[[] for _ in range(8)]
    for i,(x,y) in enumerate(E):
        if (m>>i)&1:adj[x].append(y);adj[y].append(x)
    V={i for i in range(8) if adj[i]}
    if any(len(adj[i])!=2 for i in V):return False
    seen={min(V)};stack=list(seen)
    while stack:
        x=stack.pop()
        for y in adj[x]:
            if y not in seen:seen.add(y);stack.append(y)
    return seen==V
cycles=[i for i in range(1,4096) if is_cycle(i)]
print("actual cycles",cycles)
def cycs(a):return [c for c in cycles if a&c==c]
forests=[not cycs(a) for a in range(4096)]
valid=[]
for a in range(N):
    if not forests[a]:continue
    cs=cycs(a|e|f)
    if len(cs)==1 and cs[0]&(e|f)==(e|f):valid.append((a,cs[0]))
print("valid",len(valid))
# rows indexed by O (degree1),D (degree2), coefficient left computed from pairs
L=defaultdict(int)
for a in range(N):
    for b in range(N):
        w=(a^b,a&b)
        L[w]+=int(forests[a|e] and forests[b|f])-int(forests[a] and forests[b|e|f])
# literal diagonal and off-diagonal pair terms grouped
diag=Counter();R=defaultdict(Counter)
for i,(a,c) in enumerate(valid):
    for j in range(i,len(valid)):
        b,k=valid[j]
        T=c&k&1023
        s=T
        while True:
            o=(a^b)|s; d=(a&b)^s
            assert not o&d
            if i==j or c==k:diag[o,d]+=1 if i==j else 2
            else:R[o,d][tuple(sorted(((s,c),(s,k))))]+=1
            if s==0:break
            s=(s-1)&T
rows=[]
vars={}
for w in L.keys()|R.keys()|diag.keys():
    v=L[w]-diag[w]; tot=sum(R[w].values())
    # Check that possible ±1 terms satisfy parity or magnitude first
    if v%2 or abs(v//2)>tot or (tot-v//2)%2:
        print("direct impossible",w,L[w],diag[w],tot);raise SystemExit
    eq=0
    for (a,b),c in R[w].items():
        if c%2:
            for x in [a,b]:
                if x not in vars:vars[x]=len(vars)
                eq^=1<<vars[x]
    rows.append((eq,((tot-v//2)//2)%2,w))
pivots={}
# short certificate by low rows with few variables
rows.sort(key=lambda z:(z[0].bit_count(),z[2]))
for eq,r,w in rows:
    comb={w}
    while eq:
        k=eq.bit_length()-1
        if k not in pivots:pivots[k]=(eq,r,comb);break
        a,b,c=pivots[k];eq^=a;r^=b;comb^=c
    if not eq and r:
        print("contradiction",len(comb),sorted(comb))
        for w in sorted(comb):print(w,L[w],diag[w],dict(R[w]))
        break
else:print("no contradiction!")
