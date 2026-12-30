import sympy as S
r,t,X,Y,s=S.symbols('r t X Y s')
D=t+1; P=[(s,r*(1-s)),(1+t*s,0),(D*(1-s),D*s),(0,D-(D-r)*s)]
f=[lambda u,v:r*u+v, lambda u,v:v,lambda u,v:u+v,lambda u,v:u]
def path(word):
 q=[X,Y]
 for i,j,k in zip(word,word[1:],word[2:]):
  h0=f[j](*P[i]); h2=f[j](*P[k]);
  q.append(S.factor((S.sympify(h0).subs(s,q[-2])-S.sympify(h2).subs(s,0))/S.diff(h2,s)))
 return q
U='0123123123';V='0123123123012312312312';

from fractions import Fraction as F
import math
a=1/r;b=(r-1)/r**2
p=a-1/t; q=a+b-(1-a)/t
D=1-a*b; L=S.factor((p-a*q)/D); H=S.factor(q-b*L)
cut=(r**4-2*r**2+3*r-1)/(r-1)**2
print('threshold and normalizing', S.factor(cut-(r**2+r-1)),S.factor(1/(cut+1)))
print('margins',S.factor((L-(r-1)/t)/(t-cut)),S.factor((1-r**2/t-H)/(t-cut)))
print('separation horizontal',S.factor((1-b*(1-b)/D)-(1-a*(1-a)/D)))
print('separation vertical coarse',S.factor(q-b-p))
h=0.045
for _ in range(10): h-=(math.exp(-10*h)+math.exp(-22*h)-1)/(-10*math.exp(-10*h)-22*math.exp(-22*h))
print('h',h)
for w,cap,expn in [(U,a,1),(V,b,2)]:
 coords=path(list(map(int,w+'01')))
 assert S.simplify(coords[-2]-(1-X)/cap)==0
 assert S.simplify(coords[-1]-((p-a*Y) if w==U else(q-b*Y)))==0
 # test FOR ENTIRE domain t>r^2+r-1 without using author's threshold; simple orthant polynomial inequalities on active extrema, no input sampling
 u,v=S.symbols('u v',positive=True)
 tests=0
 for i,val in enumerate(coords):
  x=Y if i%2 else X
  lo,hi=(((r-1)/t,1-r**expn/t) if i%2 else(1-cap,1))
  assert S.simplify(S.diff(val,x,2))==0
  for ep in(lo,hi):
   for c in(val,1-val):
    n,d=S.fraction(S.factor(c.subs(x,ep).subs(t,r**2+r-1+v).subs(r,1+u)))
    assert all(c>=0 for c in S.Poly(n,u,v).coeffs()) and all(c>=0 for c in S.Poly(d,u,v).coeffs()),(i,n,d)
    tests+=1
 print(w,tests,'orthant inequalities')
 # exact signs of adjacent cross product, all intermediate positive charts
 E=[(S.diff(i,s),S.diff(j,s)) for i,j in P]
 for i,j in zip(w+'0',w[1:]+'01'):
  x1,y1=E[int(i)];x2,y2=E[int(j)]
  d=S.Poly(S.expand((x1*y2-x2*y1).subs(t,r**2+r-1+v).subs(r,1+u)),u,v)
  assert all(q>=0 for q in d.coeffs()) and any(q>0 for q in d.coeffs()),d
 print('charts pass')
for rr in [F(1001,1000),F(3,2),F(2),F(71,3)]:
 rr=S.Rational(rr.numerator,rr.denominator); tc=cut.subs(r,rr)
 for dt in[S.Rational(-1,1000),0,S.Rational(1,1000)]:
  sign=S.sign((L-(r-1)/t).subs({r:rr,t:tc+dt}));assert sign==S.sign(dt)
print('threshold controls: 12/12')
print('r=1 V degeneracy denominator', S.factor(1/b))

# Independent formulas for side-word parsing: the block before the first zero of a 12-gap and all zeros not so classified mark true starts.
from itertools import product
U='0123123123';V='0123123123012312312312'
nrot=0
for n in range(1,8):
 for labels in product([U,V],repeat=n):
  w=''.join(labels)
  # Cut through every possible phase, then recover starts via cyclic zero gaps.
  acc=0;starts=set()
  for k in labels: starts.add(acc);acc+=len(k)
  for off in range(len(w)):
   z=[i for i in range(len(w)) if w[(i+off)%len(w)]=='0']
   gap=lambda j:(z[(j+1)%len(z)]-z[j])%len(w) or len(w)
   rec={v for j,v in enumerate(z) if gap(j)==10}
   assert rec=={(s-off)%len(w) for s in starts}
   for j,v in enumerate(z):
    assert gap(j) in(10,12)
    if gap(j)==12: assert gap((j-1)%len(z))==10
   nrot+=1
print('cyclic phase reconstructions',nrot)
# Independent physical lattice table chart identity by evaluating affine map on the 4 vertices.
vp=[(0,2),(1,0),(15,0),(0,15)]
assert [(2-y,2*x+y-2) for x,y in vp]==[(0,0),(2,0),(2,28),(-13,13)]
