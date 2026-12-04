#!/usr/bin/env python3
"""Exact integer certificate for the degree-six FPI maximal-branch obstruction.

No floating point and no numerical root solving. The companion proof gives
all interval error bounds and the connected-parameter argument. This verifies
the finite winding barrier and the algebraic zero-free spectral factor.
"""
from math import isqrt,factorial
from collections import defaultdict

def add(*polys):
    r=defaultdict(int)
    for p in polys:
        for k,v in p.items(): r[k]+=v
    return {k:v for k,v in r.items() if v}
def scale(p,c): return {k:v*c for k,v in p.items() if v*c}
def mul(p,q):
    r=defaultdict(int)
    for (a,b),u in p.items():
        for (i,j),v in q.items():r[a+i,b+j]+=u*v
    return {k:v for k,v in r.items() if v}
def power(p,n):
    r={(0,0):1}
    for _ in range(n): r=mul(r,p)
    return r
def shift(p,k,l):return {(i+k,j+l):a for (i,j),a in p.items()}
one={(0,0):1}; X={(1,0):1}; Y={(0,1):1}
# Physical scattering recurrence. Polynomial keys are (q-power,z-exponent).
a=one;b={}
for j,sg in zip(range(-3,4),(1,1,-1,1,-1,1,1)):
    a,b=add(a,scale(shift(b,1,-j),-sg)),add(b,scale(shift(a,1,j),sg))
# P(x,z^-1) with x=q², and real symmetric b Laurent.
P=add(one,scale(shift(one,1,1),2),scale(shift(one,1,2),-1),
      scale(shift(one,2,2),-2),scale(shift(one,2,3),4),
      shift(one,1,4),scale(shift(one,2,4),-3),scale(shift(one,3,4),-3),
      scale(shift(one,1,5),-2),scale(shift(one,2,5),-4),scale(shift(one,1,6),-1))
assert a=={(2*i,-j):v for (i,j),v in P.items()}
B={(1,0):1,(3,0):-1,(5,0):1,(7,0):-1}
for j in (-3,3): B[1,j]=1
for j in (-2,2): B[1,j]=1;B[3,j]=3
for j in (-1,1): B[1,j]=-1
assert b==B
# P(±1)=(1+x)²(1−3x).
def eval_second(p,y):
    r=defaultdict(int)
    for (i,j),v in p.items():r[i,0]+=v*y**j
    return {k:v for k,v in r.items() if v}
E=mul(power(add(one,X),2),add(one,scale(X,-3)))
assert eval_second(P,1)==eval_second(P,-1)==E
# Re P(z), Im P(z)/Im(z), |z|=1, Re(z)=y,
# from exact Chebyshev T_d and U_{d−1} recursions.
T=[one,Y];U=[one,scale(Y,2)]
for j in range(2,7):
    T.append(add(scale(mul(Y,T[-1]),2),scale(T[-2],-1)))
    U.append(add(scale(mul(Y,U[-1]),2),scale(U[-2],-1)))
R=add(*(scale(shift(T[j],i,0),v) for (i,j),v in P.items()))
I=add(*(scale(shift(U[j-1],i,0),v) for (i,j),v in P.items() if j))
assert all(i>=1 and v%4==0 for (i,j),v in I.items())
H={(i-1,j):-v//4 for (i,j),v in I.items()} # I=−4x H
# Explicit Bezout identity S R + Tcoef H = (1+x)^4(3x−1).
Scoef={(2,3):16,(2,2):4,(2,1):-8,(2,0):-1,
       (1,4):16,(1,3):16,(1,2):-16,(1,1):-8,(1,0):2,(0,0):-1}
Tcoef=scale(shift({(2,4):16,(2,3):4,(2,2):-16,(2,1):-3,(2,0):2,
                  (1,5):16,(1,4):16,(1,3):-24,(1,2):-16,(1,1):8,(1,0):2,(0,1):-1},1,0),4)
right=mul(power(add(one,X),4),add(scale(X,3),scale(one,-1)))
assert add(mul(Scoef,R),mul(Tcoef,H))==right
print("PASS exact physical Laurent recurrence, complementary polynomial and Bezout identity")

# Finite FPI recurrence at q=23/40. Each integer represents real value / Q.
m=3;nsteps=553;Q=10**700;Q2=Q*Q;D=2129
assert 3*23*23<40*40
assert factorial(401)>Q
assert 6**11*403<10**13
assert 4**7*10**13<10**18
assert 9**nsteps*10**20*10**100<Q
root=isqrt(D*Q2)
assert root**2<=D*Q2<(root+1)**2 and root>=Q
den=D**3*root
c3=2*23*40**6*Q2//den
c2=2*23*40**4*(40**2+3*23**2)*Q2//den
c0=23*(40**6-23**2*40**4+23**4*40**2-23**6)*Q2//den
target=[c0,-c3,c2,c3]
assert c3>0

def tr(a,b):
    """Integer division toward zero, for positive divisor b."""
    return a//b if a>=0 else -((-a)//b)

def trig(p,div):
    t=tr(p,div)
    assert abs(t)<=Q
    tt=t*t
    st=sn=t;ct=cs=Q
    for k in range(1,201):
        st=tr(-st*tt,Q2*(2*k)*(2*k+1))
        ct=tr(-ct*tt,Q2*(2*k)*(2*k-1))
        sn+=st;cs+=ct
    for _ in range(11):
        sn,cs=tr(2*sn*cs,Q),tr(cs*cs-sn*sn,Q)
    return cs,sn

u=[0]*4
M=2*m;L=2*M+1
for n in range(nsteps):
    assert all(abs(v)<=(3*n+1)*Q for v in u)
    phase=[trig(v,2048 if i==0 else 4096) for i,v in enumerate(u)]
    aa=[0]*L;bb=[0]*L;aa[M]=Q
    for j in range(-m,m+1):
        cs,sn=phase[abs(j)]
        def at(v,k):return v[k] if 0<=k<L else 0
        na=[tr(cs*aa[k]-sn*at(bb,k+j),Q) for k in range(L)]
        nb=[tr(cs*bb[k]+sn*at(aa,k-j),Q) for k in range(L)]
        aa,bb=na,nb
    approxF=[bb[M]]+[2*bb[M+j] for j in range(1,m+1)]
    u=[x+c-f for x,c,f in zip(u,target,approxF)]
    if (n+1)%100==0 or n+1==nsteps:
        print("step",n+1,"top numerator / Q, first 24 fractional digits:",
              tr(u[m]*10**24,Q))
# Strong rational cut, with error < 10^-100 in actual iterate.
assert 10*u[m]>64*Q
assert 64*7>10*44  # 6.4 > 44/7 > 2π
print("PASS top doubled phase > 6.4 at step 553; exact error < 10^-100")
print("Q exponent 700; top numerator",u[m])
