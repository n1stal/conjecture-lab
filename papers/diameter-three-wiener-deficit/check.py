"""All graph computations below are finite controls, not proofs. Python 3 only."""
from itertools import combinations
from math import comb
from collections import deque

def dist(g):
 n=len(g); out=[]
 for a in range(n):
  ds=[n+1]*n; ds[a]=0; todo=deque([a])
  while todo:
   x=todo.popleft()
   for y in g[x]:
    if ds[y]==n+1: ds[y]=ds[x]+1;todo.append(y)
  out.append(ds)
 return out

def tur(n,p):
 a,r=divmod(n,p);return comb(n,2)-(p-r)*comb(a,2)-r*comb(a+1,2)

enum=0; dense=0; neg=0; budgets=set()
for n in range(4,7):
 E=list(combinations(range(n),2))
 for em in range(1<<len(E)):
  m=em.bit_count()
  if m<n-1:continue
  g=[set() for _ in range(n)]
  for j,(a,b) in enumerate(E):
   if em>>j&1:g[a].add(b);g[b].add(a)
  ds=dist(g)
  if max(map(max,ds))!=3:continue
  enum+=1
  w=max(len(s) for k in range(1,n+1) for s in combinations(range(n),k) if all(b in g[a] for a,b in combinations(s,2)))
  A=sum(sum(t<=2 for t in d) for d in ds); D=m+(A-n)//2
  q=max(sum((em>>j&1) for j,(a,b) in enumerate(E) if s>>a&1 and s>>b&1)-2*s.bit_count() for s in range(1<<n))
  assert 0<=q+2*n-m and (q+2*n-m)**2<=20*w*A
  for p in range(w,n+1):
   budgets.add((n,p,m));dense+=1
   assert (2*D+n-4*m)*(p-1)>=2*m
   # Wrong sign on the n/2 lower-order correction
   neg+=(2*D-n-4*m)*(p-1)<2*m
for n in range(4,7):
 for p in range(2,n+1):
  assert {m for N,P,m in budgets if (N,P)==(n,p)}==set(range(n-1,tur(n-2,p)+n-1))
assert neg>0
print(f"exhaustive labelled diameter-three graphs {enum}; graph/cap lower-bound tests {dense}; wrong finite dense correction rejected {neg}")

builds=pairs=0
for z in range(2,7):
 for k in range(2,11):
  for per in (1,3,6):
   ts=[per+(i%3==1) for i in range(k)];s=z*(2*k+1)+1
   n=2*k+sum(ts)+z+s;g=[set() for _ in range(n)]
   def add(a,b):g[a].add(b);g[b].add(a)
   for i in range(k):
    for j in range(i+1,k):add(2*i+1,2*j)
   t=2*k
   for i,T in enumerate(ts):
    for _ in range(T):add(t,2*i);add(t,2*i+1);t+=1
   N=t
   for i in range(z):
    for j in range(i):add(N+i,N+j)
    for b in range(k):add(N+i,2*b+(i%2))
   ss=[0]*z
   for v in range(s):add(N+z+v,N+v%z);ss[v%z]+=1
   m=sum(map(len,g))//2
   ds=dist(g);assert max(map(max,ds))==3
   T=sum(ts);d1=4*comb(k,2)+k+(k+3)*T+sum(comb(i,2) for i in ts)
   D=m+sum(ds[x][y]<=2 for x,y in combinations(range(n),2))
   assert m==2*n+comb(k,2)+(z-4)*k+comb(z,2)-2*z-s
   assert D==d1+z*(N+k)+2*comb(z,2)+(k+z+1)*s+sum(comb(j,2) for j in ss)
   # Densify only the satellite block and ensure no satellite/terminal short cut.
   edges=[(N+z+a,N+z+b) for a,b in combinations(range(s),2) if a%z!=b%z]
   for a,b in edges[::3]:add(a,b)
   ds=dist(g);assert max(map(max,ds))==3 and all(ds[x][y]==3 for x in range(2*k,N) for y in range(N+z,n))
   builds+=1;pairs+=n*(n-1)
print(f"exact two-port families (stock/filled) {2*builds}; independently computed pair distances {pairs}")

# Wrong claim that the complete graph on n-2 always gives the upper endpoint.
assert tur(4,2)+4==8 < comb(4,2)+4

