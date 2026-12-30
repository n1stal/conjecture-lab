if not __debug__: raise RuntimeError('Run without -O: assertions are proof obligations.')
from math import gcd,isqrt,lcm
from fractions import Fraction as F
from collections import defaultdict, Counter
from functools import total_ordering
@total_ordering
class S:
 def __init__(self,a,b=0,d=1):
  t=gcd(gcd(a,b),d) * (1 if d>0 else -1)
  assert d
  self.a,self.b,self.d=a//t,b//t,d//t
 def __repr__(x):return f'({x.a},{x.b})/{x.d}'
 def __hash__(x):return hash((x.a,x.b,x.d))
 def __eq__(x,y):
  if not isinstance(y,S):y=S(y)
  return (x.a,x.b,x.d)==(y.a,y.b,y.d)
 def __neg__(x):return S(-x.a,-x.b,x.d)
 def __add__(x,y):
  if not isinstance(y,S):y=S(y)
  return S(x.a*y.d+y.a*x.d,x.b*y.d+y.b*x.d,x.d*y.d)
 __radd__=__add__
 def __sub__(x,y):return x+(-y)
 def __rsub__(x,y):return y+(-x)
 def __mul__(x,y):
  if not isinstance(y,S):y=S(y)
  return S(x.a*y.a+5*x.b*y.b,x.a*y.b+x.b*y.a,x.d*y.d)
 __rmul__=__mul__
 def __truediv__(x,y):
  if not isinstance(y,S):y=S(y)
  return S((x.a*y.a-5*x.b*y.b)*y.d,(x.b*y.a-x.a*y.b)*y.d,x.d*(y.a*y.a-5*y.b*y.b))
 def __lt__(x,y):
  z=x-y
  if z.b==0:return z.a<0
  # irrational radical never integer; floor signed radical exactly
  return z.a+(isqrt(5*z.b*z.b) if z.b>0 else -isqrt(5*z.b*z.b)-1)<0
def interp(a,b,t):return a+(b-a)*t
def proj(P,j):
 a,b=P[j],P[(j+1)%4]
 return tuple((b[0]-a[0])*y-(b[1]-a[1])*x for x,y in P)
def branch(P,i,j,t):
 h=proj(P,j);g=interp(h[i],h[(i+1)%4],t)
 # Every regular chord crosses boundary twice. No orientation predicate.
 K=[k for k in range(4) if k!=i and min(h[k],h[(k+1)%4])<g<max(h[k],h[(k+1)%4])]
 if len(K)!=1:return None
 k=K[0]
 f=lambda s:(interp(h[i],h[(i+1)%4],s)-h[k])/(h[(k+1)%4]-h[k])
 return k,f
def stepbox(P,B):
 i,j,U,V=B;x,y=U;z,w=V
 b=branch(P,i,j,(x+y)/2);assert b is not None
 k,f=b;u,v=f(x),f(y);assert 0<=min(u,v)<max(u,v)<=1
 return j,k,V,(u,v)
def unordered(B):
 i,j,U,V=B;return i,j,*sorted(U),*sorted(V)
def point(P,i,j,x,y):
 b=branch(P,i,j,x);assert b
 k,f=b;return j,k,y,f(x)
def least(P,Z,n):
 Q=Z
 for m in range(1,n+1):
  Q=point(P,*Q)
  if Q==Z:return m
 return None
def check(P,seeds,expected):
 boxes=defaultdict(list); periods=[]
 for B in seeds:
  R=B;i,j,U,V=B
  roots={};hit={}; word=[]
  for t in range(2000):
   C=unordered(R)
   if C in roots:break
   roots[C]=t;word.append(R[0]);R=stepbox(P,R)
  assert C==unordered(B);n=t
  for c in roots:boxes[c[:2]].append(c[2:])
  X=tuple((a+b)/2 for a,b in (U,V));Z=(i,j,*X)
  assert least(P,Z,n)==n
  for t in range(1,4*n+1):
   if t==1:R=B
   # trace each original boundary side while the interior follows its unique branch;
   # hitting phase vertex means whole original face is singular.
   for h,(a,b) in enumerate(R[2:]):
    for e,v in enumerate((a,b)):
     if v==0 or v==1:hit.setdefault(((h+t-1)%2,e),t-1)
   R=stepbox(P,R)
   if R==B and t%2==0:break
  assert R==B and t%2==0 and len(hit)==4,(n,hit)
  face=[hit[p,e] for p in (0,1) for e in (0,1)]
  if len(seeds)==5: assert face=={3:[0,5,8,2],9:[5,0,14,6],39:[0,57,96,18],98:[0,57,0,96],59:[57,5,0,116]}[n]
  print('face witnesses',n,face)
  Z=(i,j,interp(*U,S(1,0,3)),interp(*V,S(2,0,5)))
  m=least(P,Z,t);assert m==t
  periods.extend((n,m))
  print('tile',n,'identity',t,'4 singular faces',''.join(map(str,word)) if n==98 else '')
 for key,Bs in boxes.items():
  A=S(0)
  for m,(x,y,z,w) in enumerate(Bs):
   for a,b,c,d in Bs[:m]:assert min(y,b)<=max(x,a) or min(w,d)<=max(z,c)
   A+=(y-x)*(w-z)
  assert A==1,(key,A)
 assert len(boxes)==6
 if len(seeds)==5: assert [len(boxes[k]) for k in sorted(boxes)]==[53,64,37,27,16,11]
 assert sorted(periods)==sorted(expected)
 print('chart count',[(k,len(v)) for k,v in sorted(boxes.items())],'periods',sorted(periods),'lcm',lcm(*periods))
phi=S(1,1,2); Z=S(0);I=S(1)
def polygon(a,b):return ((Z,Z),(I,Z),(a,b),(Z,I))
P=polygon(S(2),S(2,1))
ss=[(Z,2-phi,2-phi,phi-1),(2-phi,I,2*phi-3,2-phi),(Z,5-3*phi,5*phi-8,5-3*phi),(Z,5-3*phi,Z,5*phi-8),(5-3*phi,2-phi,Z,5*phi-8)]
check(P,[(0,1,(a,b),(c,d)) for a,b,c,d in ss],[3,9,12,36,39,59,98,156,196,236])
def admiss(P,i,j,x,y,N):
 # replay symbol word from an interior state. Intersect all inequalities in initial coordinates.
 zero=x*0;one=zero+1;B=[[zero,one],[zero,one]];lo=[zero,zero];hi=[one,one]
 W=[]
 for t in range(N):
  W.append(i)
  k,f=branch(P,i,j,x);p=t%2;lo[p],hi[p]=f(lo[p]),f(hi[p])
  l=lo[p]/(lo[p]-hi[p]);u=(1-lo[p])/(hi[p]-lo[p])
  B[p][0]=max(B[p][0],min(l,u));B[p][1]=min(B[p][1],max(l,u))
  i,j,x,y=j,k,y,f(x)
 return tuple(tuple(s) for s in B),W
D=polygon(S(3),S(4));found={}
for m in range(1,14):
 for n in range(1,12):
  s,t=S(m,0,17),S(n,0,13)
  try:k=least(D,(0,1,s,t),36)
  except AssertionError:continue
  if k in (20,36) and k not in found:
   b,_=admiss(D,0,1,s,t,k);found[k]=(0,1,*b)
 if len(found)==2:break
print('published control seeds',found)
check(D,list(found.values()),[9,10,20,36])
# positive and negative controls for exact arithmetic and primitive-ness on perturbed shape
D=polygon(S(2),S(2001,1000,1000)) # b=2+sqrt5+1/1000
assert least(D,(0,1,S(1,0,53),S(1,0,31)),236) is None
print('perturbed golden control: no return through 236 at 1/53,1/31')


