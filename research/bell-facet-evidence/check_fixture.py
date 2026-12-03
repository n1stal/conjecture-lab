"""Self-contained exact integer certificate; no third-party dependencies."""
from itertools import product
P = [
[4406,45,85,-237,-21,129,-92,-62,165],
[8,-516,-16,-62,71,-460,130,85,300],
[216,-329,-33,153,-131,230,-340,87,-101],
[-111,-337,33,-238,-173,248,128,-324,-54],
[15,53,-134,-214,-86,67,-28,-23,-146],
[2,-39,39,257,110,25,-31,-359,-16],
[-391,-53,-91,37,194,-152,-147,147,-368],
[226,-8,33,-238,-108,-301,267,-172,-341],
[23,136,52,-18,-102,-246,-369,-247,-137],
]
X=[[1]+[1-2*((k>>i)&1) for i in range(8)] for k in range(256)]
PX=[[sum(a[i]*P[i][j] for i in range(9)) for j in range(9)] for a in X]
roots=[]
for i,j in product(range(256),repeat=2):
    s=sum(p*b for p,b in zip(PX[i],X[j]))
    assert s>=0
    if s==0:roots.append((i,j))
assert len(roots)==80
# Mod a prime, rank 80 proves rational rank at least 80; at most 80 from the row count.
p=1009
A=[[a*b%p for a in X[i] for b in X[j]] for i,j in roots]
r=0
for j in range(81):
    piv=next((i for i in range(r,len(A)) if A[i][j]),None)
    if piv is None:continue
    A[r],A[piv]=A[piv],A[r]
    inv=pow(A[r][j],-1,p)
    A[r]=[(a*inv)%p for a in A[r]]
    for i in range(r+1,len(A)):
        c=A[i][j]
        A[i]=[(a-c*b)%p for a,b in zip(A[i],A[r])]
    r+=1
    if r==len(A):break
assert r==80
rows={}
for i,j in roots:rows.setdefault(i,set()).add(j)
assert all(not a&b or a==b for a,b in product(rows.values(),repeat=2))
assert len({frozenset(a) for a in rows.values()})==51
assert all(any(X[i][a]==s and X[j][b]==t for i,j in roots)
           for a,b in product(range(1,9),repeat=2) for s,t in product([-1,1],repeat=2))
i,j=divmod(38505,256)
i2,j2=divmod(27030,256)
assert (i,j) in roots and (i2,j2) in roots
assert i^i2==255 and j^j2==255
u=[1]+[0]*7
v=[-1]+[0]*7
q=sum(-P[a+1][b+1]*X[i][a+1]*X[j][b+1]*(u[a]-v[b])**2 for a,b in product(range(8),repeat=2))
assert q==-979
print('80 exact tight roots, rank 80, 51 complete biclique components, full event coverage.')
print('Negative tangent witness:',q,'(this facet IS quantum-violated).')
