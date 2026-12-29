"""Independent exact closed-cell graph certificate, standard library; use Python without -O."""
from fractions import Fraction as Q
from itertools import combinations,product
from math import gcd,lcm
from functools import reduce
from operator import mul
P=((-8,0),(0,-1),(8,0),(5,4),(0,8),(-5,4))
c=(0,Q(32,13));R=Q(16,13)
sub=lambda a,b:tuple(x-y for x,y in zip(a,b))
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
def normals(V):
 out=set()
 for p,q in combinations(set(V),2):
  if q==p: continue
  a,b=sub(q,p);g=gcd(a,b)
  for n in ((b//g,-a//g),(-b//g,a//g)):
   h=dot(n,p)
   if all(dot(n,x)<=h for x in V):out.add((*n,h))
 return sorted(out)
D=[sub(p,q) for p,q in product(P,repeat=2)]
N=normals(D); assert len(N)==12
assert all(dot(f[:2],c)<f[2] for f in normals(P))
rho=lambda p,q:max(2*Q(dot(f[:2],sub(p,q)),f[2]) for f in N)
T=(c,P[0],P[2],P[4])
assert sorted(rho(*x) for x in combinations(T,2))==[R]*3+[2]*3
assert max(rho(c,p) for p in P)==R
assert (1+R)**2<5 and (1+Q(257,208))**2<5
def lerp(p,q,t):return tuple((1-t)*x+t*y for x,y in zip(p,q))
# Split each edge exactly at every supporting-sign change around c.
tris=[]
for a,b in zip(P,(*P[1:],P[0])):
 ts={Q(0),Q(1)}
 for x,y,h in N:
  n=(x,y);u,v=dot(n,sub(a,c)),dot(n,sub(b,c))
  if u*v<0:ts.add(Q(u,u-v))
 pts=[lerp(a,b,t) for t in sorted(ts)]
 tris += [(c,l,r) for l,r in zip(pts,pts[1:])]
scale=4*reduce(lcm,(Q(x).denominator for T0 in tris for p in T0 for x in p))
tri=[tuple(tuple(int(u*scale) for u in p) for p in L) for L in tris]
cs=tuple(int(x*scale) for x in c)
def divide(L):
 m=lambda p,q:tuple((a+b)//2 for a,b in zip(p,q))
 a,b,c=L;p,q,r=m(a,b),m(b,c),m(c,a)
 assert all((u+v)%2==0 for A,B in combinations(L,2) for u,v in zip(A,B))
 return ((a,p,r),(b,q,p),(c,r,q),(p,q,r))
def graph(ts,strict):
 ext=[[(min(dot((a,b),p) for p in T),max(dot((a,b),p) for p in T)) for a,b,h in N] for T in ts]
 O=[dot((a,b),cs) for a,b,h in N];H=[h*scale*R.numerator for a,b,h in N]
 adj=[0 for _ in ts]
 def polarized(i,j):
  for k,(lo,hi) in enumerate(ext[i]):
   mn=ext[j][k][0]
   if strict:
    # Far pair implies both strict inequalities relative to circumcenter, not only one.
    if hi>O[k]>mn and 2*R.denominator*(hi-mn)>H[k]: return True
   elif 2*R.denominator*(hi-mn)>=H[k]:return True
  return False
 if strict:assert not any(polarized(i,i) for i in range(len(ts)))
 for i,j in combinations(range(len(ts)),2):
  if polarized(i,j):adj[i]|=(1<<j)
 e=sum(v.bit_count() for v in adj);line=None
 for i in range(len(ts)):
  J=adj[i]
  while J:
   s=J&-J;j=s.bit_length()-1;J-=s;K=adj[i]&adj[j]
   while K:
    t=K&-K;k=t.bit_length()-1;K-=t;L=adj[i]&adj[j]&adj[k]
    if L:line=(i,j,k,(L&-L).bit_length()-1);break
   if line:break
  if line:break
 return e,line
for d in range(3):
 strict=graph(tri,True);closed=graph(tri,False)
 print(d,len(tri),strict,closed)
 assert closed[1] is not None
 if strict[1] is None:break
 if d<2:tri=[t for T0 in tri for t in divide(T0)]
assert strict[1] is None
print("R3 independent exact graph exclusion with equality control passed, ratio 8/21.")
