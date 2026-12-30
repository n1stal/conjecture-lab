if not __debug__: raise RuntimeError('Run without -O: assertions are proof obligations.')
from math import gcd,lcm
from functools import total_ordering
from collections import Counter
@total_ordering
class F:
 __slots__=('a','b','c')
 def __init__(s,a=0,b=0,c=1):
  if isinstance(a,F):s.a,s.b,s.c=a.a,a.b,a.c;return
  assert c
  g=gcd(gcd(a,b),c)*(1 if c>0 else -1)
  s.a,s.b,s.c=a//g,b//g,c//g
 def __neg__(s):return F(-s.a,-s.b,s.c)
 def __add__(s,x):
  x=F(x);return F(s.a*x.c+x.a*s.c,s.b*x.c+x.b*s.c,s.c*x.c)
 __radd__=__add__
 def __sub__(s,x):return s+-F(x)
 def __rsub__(s,x):return -s+x
 def __mul__(s,x):
  x=F(x);return F(s.a*x.a+s.b*x.b,s.a*x.b+s.b*x.a+s.b*x.b,s.c*x.c)
 __rmul__=__mul__
 def __truediv__(s,x):
  x=F(x);return s*F(x.c*(x.a+x.b),-x.c*x.b,x.a*(x.a+x.b)-x.b*x.b)
 def __eq__(s,x):
  x=F(x);return (s.a,s.b,s.c)==(x.a,x.b,x.c)
 def __lt__(s,x):
  z=s-F(x);a,b=2*z.a+z.b,z.b
  if b==0:return a<0
  if a>=0 and b>=0:return False
  if a<=0 and b<=0:return True
  return (a*a<5*b*b) if b<0 else (a*a>5*b*b)
 def __repr__(s):return str((s.a,s.b,s.c))
z,o=F(),F(1); f=F(0,1)
p=[(z,z),(o,z),(F(2),1+2*f),(z,o)]
sub=lambda a,b: tuple(x-y for x,y in zip(a,b))
cr=lambda a,b:a[0]*b[1]-a[1]*b[0]
v=[sub(p[(i+1)%4],p[i]) for i in range(4)]
T={}
for i in range(4):
 for j in range(4):
  if cr(v[i],v[j])<=z:continue
  bs=[]
  for k in range(4):
   if cr(v[j],v[k])<=z:continue
   A=cr(v[i],v[j])/cr(v[k],v[j]);B=cr(sub(p[i],p[k]),v[j])/cr(v[k],v[j])
   assert A<0
   low=max(z,(o-B)/A);hi=min(o,(z-B)/A)
   if low<hi:bs.append((low,hi,k,A,B))
  bs.sort(); assert bs[0][0]==z and bs[-1][1]==o and all(r[1]==s[0] for r,s in zip(bs,bs[1:]))
  for r,s in zip(bs,bs[1:]):
   assert r[3]*r[1]+r[4] in (z,o) and s[3]*s[0]+s[4] in (z,o)
  T[i,j]=bs
tot=Counter();area=z;num=0;pts={}
for origin in T:
 i,j=origin
 stack=[(i,j,(z,o),(z,o),o,z,o,z,0)]
 P=Counter();a0=z
 while stack:
  i,j,(L,U),R,m,c,n,d,t=stack.pop()
  num+=1
  if (i,j)==origin and t:
   X=Y=None
   if t%2:
    assert m*n!=o
    X=(m*d+c)/(o-m*n);Y=n*X+d
   elif m!=o and n!=o:
    X=c/(o-m);Y=d/(o-n)
   elif m==o or n==o:
    assert m==o and n==o
   if X is not None and L<X<U and R[0]<Y<R[1]:
    def hx(x):return (x.a,x.b,x.c)
    key=(i,j,hx(X),hx(Y));pts[key]=min(t,pts.get(key,t))
  if (i,j)==origin and t and t%2==0 and m==o and c==z and n==o and d==z:
   P[t]+=1;a0+=(U-L)*(R[1]-R[0]);continue
  assert t<236,(origin,t)
  for l,u,k,A,B in T[i,j]:
   ll,uu=max(L,l),min(U,u)
   if ll<uu:stack.append((j,k,R,(A*uu+B,A*ll+B),n,d,A*m,A*c+B,t+1))
 assert a0==o
 print(origin,dict(P),a0)
 tot.update(P);area+=a0*cr(v[origin[0]],v[origin[1]])
print('nodes',num,'totals',dict(tot),'area',area,'common exponent',lcm(*tot))
print('first fixed point return times',dict(sorted(Counter(pts.values()).items())))
assert num==26497 and tot=={12:3,36:9,156:39,196:98,236:59}
assert Counter(pts.values())=={3:3,9:9,39:39,59:59,98:98}
assert area==7+6*f and lcm(*tot)==1352988

