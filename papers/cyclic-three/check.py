import math,itertools
from fractions import Fraction as F
from functools import reduce
import sympy as sy
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def scale(a,c):return tuple(c*x for x in a)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def cross(a,b):return a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]
def det(a,b,c):return dot(a,cross(b,c))
def circ(k):
 if k is None:return F(-1),F(0)
 return (1-k*k)/(1+k*k),2*k/(1+k*k)
def rot(v):
 # composition of two fixed nonaxial rational orthogonal matrices
 x,y,z=v
 x,y=(3*x-4*y)/5,(4*x+3*y)/5
 return x,(5*y-12*z)/13,(12*y+5*z)/13
def calc(n,mode):
 m=n-2; h=F(3,5); r=F(4,5)
 X=[(r,0,h),(r,0,-h)]
 for j in range(m):
  # monotonically wind once around the far side with projective rational parameters, arc endpoints asymmetric
  u=F(-3,2)+F(29*j,10*(m-1))
  t=None if u==0 else -1/u
  c,s=circ(t)
  zp=F((j%3+1)*(-1)**(j+mode),160000+23*mode)
  hh,z=circ(zp)
  X.append((hh*c,hh*s,z))
 X=[rot(tuple(map(F,x))) for x in X]
 assert all(dot(v,v)==1 for v in X)
 D=math.lcm(*(u.denominator for v in X for u in v))
 Y=[tuple(int(D*u) for u in v) for v in X]
 d=sub(Y[0],Y[1]); fac=[]
 for a,b,c in itertools.combinations(range(n),3):
  hvec=cross(sub(Y[b],Y[a]),sub(Y[c],Y[a]))
  ss=[dot(hvec,sub(v,Y[a])) for v in Y]
  if min(ss)<0<max(ss):continue
  assert sum(s==0 for s in ss)==3
  fac.append((a,b,c) if max(ss)==0 else (a,c,b))
 expect={frozenset((0,1,2)),frozenset((0,1,n-1))}|{frozenset((k,i,i+1)) for k in range(2) for i in range(2,n-1)}
 assert {frozenset(f) for f in fac}==expect
 vol=sum(det(Y[a],Y[b],Y[c]) for a,b,c in fac)
 sequence=[0]+list(range(2,n))
 def shadow(order):return sum(det(d,Y[order[i-1]],Y[k]) for i,k in enumerate(order))
 sg=1 if shadow(sequence)>0 else -1
 assert sg*shadow(sequence)==vol and vol>0
 mutant=sequence[:];mutant[2],mutant[3]=mutant[3],mutant[2]
 assert abs(shadow(mutant))!=vol
 basis=[(1,0,0),(0,1,0),(0,0,1)]
 cnt=0
 for j in range(2,n):
  gr=[0,0,0]
  for f in fac:
   if j not in f:continue
   ii=f.index(j);gr=add(gr,cross(Y[f[(ii+1)%3]],Y[f[(ii+2)%3]]))
  prev=Y[0] if j==2 else Y[j-1]; nex=Y[0] if j==n-1 else Y[j+1]
  pred=scale(cross(sub(nex,prev),d),sg)
  assert tuple(gr)==pred
  for b in basis:
   t=cross(b,Y[j]); assert dot(t,gr)==dot(t,pred);cnt+=1
  assert any(cross(Y[j],gr))
 return len(fac),cnt
out=[calc(n,mode) for n in range(6,16) for mode in range(2)]
print('hulls',len(out),'faces',sum(z[0] for z in out),'axis/tangent checks',sum(z[1] for z in out),'label mutations rejected',len(out))
x=sy.symbols('x')
P=(1-x*x)*sy.chebyshevu(2,x)*(6*x-sy.chebyshevu(5,x))/3
print('P3',sy.factor(P),'P3prime',sy.factor(P.diff(x)))
for L in range(3,16):
 x0=sy.Rational(str(round(math.cos(math.pi/L),12)));x1=sy.Rational(str(round(math.cos(math.pi/(2*L)),12)))
 Q=(1-x*x)*sy.chebyshevu(L-1,x)*(2*L*x-sy.chebyshevu(2*L-1,x))/3
 assert sy.Poly(sy.diff(Q,x)).count_roots(x0,x1)==1
print('13 Sturm counts = 1 on 12-digit endpoint approximations; numerical intervals only supplement analytic uniqueness.')