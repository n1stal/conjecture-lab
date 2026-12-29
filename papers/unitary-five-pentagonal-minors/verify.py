"""Verify the sharp upper bound on five pentagonal minors of complex 5x5 unitaries.
Usage: python3 verify.py certificate.json.gz. No third-party dependencies.
Indices 0..24 stand for U_{i,j}, 25..49 for conjugates. The integer
coefficient dictionary represents a finite group average of its monomials.
Neither the coefficient test nor positivity uses floating-point arithmetic.
"""
import sys,gzip,json,itertools,collections,functools,hashlib
def require(ok,msg):
    if not ok: raise ValueError(msg)
raw=gzip.open(sys.argv[1],'rb').read()
C=json.loads(raw);require(C['format']=='F5U-degree6-1','format')
N=5; R=range(N)
def cf(x):return (x+25)%50
def group_map(x,a,b,c):
    i,j=divmod(x%25,5); i=(a*i+b)%5;j=(a*j+b)%5
    if a in (2,3):i,j=j,i
    return i*5+j+25*((x//25+c)%2)
G=[[group_map(x,a,b,c) for x in range(50)] for a,b,c in itertools.product(range(1,5),R,range(2))]
@functools.lru_cache(None)
def canonical(word):
    for x in word:require(isinstance(x,int) and 0<=x<50,'unknown variable')
    return min(tuple(sorted(g[x] for x in word)) for g in G)
def cross(x,y):return list(x)+[cf(z) for z in y]
S=collections.defaultdict(int)
def add(word,num):
    if num:S[canonical(tuple(sorted(word)))]+=num
root=int(C['rootDen']);rnd=int(C['roundDen']);hs=2*root*rnd;ls=C['Lscale'];ud=int(C['unitDen'])
require(root>0 and rnd>0 and ls>0 and ud!=0,'bad denominators')
add([],27*hs*ud)
for i in R:
    a,b=(i-1)%5,(i+1)%5;c,d=(i-2)%5,(i+2)%5
    x=[5*a+c,5*b+d];y=[5*a+d,5*b+c]
    for x0,s0 in [(x,1),(y,-1)]:
        for x1,s1 in [(x,1),(y,-1)]:
            add(cross(x0,x1),-25*hs*ud*s0*s1)
def triangle(t,d,is_sym):
    M=[[0]*d for _ in range(d)]; pairs=[(i,j) for i in range(d) for j in range(i+1)]
    require(len(t)==len(pairs),'triangle')
    for (i,j),v in zip(pairs,t):
        M[i][j]=v
        if is_sym:M[j][i]=v
    return M
size=0
for mon,K,rounded,delta,lvec in C['blocks']:
    d=len(K);size+=d;n=len(mon)
    require(d>0 and all(len(row)==n for row in K),'basis')
    require(all(len(m)<=3 for m in mon),'degree')
    v=[root*int(t) for t in rounded]
    for j,cor in delta:v[j]+=int(cor)
    H=triangle(v,d,True);L=triangle(lvec,d,False)
    # Sufficient exact PSD witness: H/hs = L*L^T/ls^2 + strictly diagonally dominant matrix with positive diagonal.
    for i in range(d):
        q=[H[i][j]*ls**2-hs*sum(a*b for a,b in zip(L[i],L[j])) for j in range(d)]
        require(q[i]>sum(abs(w) for j,w in enumerate(q) if j!=i),'failed positive definiteness')
    KH=[[sum(K[h][i]*H[h][j] for h in range(d)) for j in range(d)] for i in range(n)]
    for i in range(n):
        for j in range(n):
            add(cross(mon[i],mon[j]),-25*ud*sum(KH[i][h]*K[h][j] for h in range(d)))
for axis,i,j,word,coeff in C['unitMult']:
    require(axis in (0,1) and i in R and j in R and len(word)<=4,'bad unitary term')
    coeff=int(coeff)
    for k in R:
        x,y=(5*i+k,5*j+k) if axis==0 else (5*k+i,5*k+j)
        add(word+[x,cf(y)],-coeff)
    if i==j:add(word,coeff)
require(not any(S.values()),'polynomial coefficient mismatch')
print('PASS: all',len(S),'group-averaged coefficients cancel; all',len(C['blocks']),'PSD blocks and',size,'strict dominance rows verified; upper bound 27/25.')
print('uncompressed certificate SHA256:',hashlib.sha256(raw).hexdigest())
