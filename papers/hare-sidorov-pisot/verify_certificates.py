#!/usr/bin/env python3
# Exact rational sign certificates accompanying the Pisot article.
import sympy as s
from sympy import Rational as R
a,b,c,d,q,u = s.symbols('a b c d q u')
T = 5 * a ** 3 + 7 * a ** 2 - 18 * a + 5
U = 5 * a ** 3 + 17 * a ** 2 + 8 * a - 5
V = a ** 4 + 2 * a ** 3 - a ** 2 + 3 * a - 1
W = c ** 4 + 3 * c ** 3 + c ** 2 + 2 * c - 1
N = 5 * a ** 4 * c ** 3 + 18 * a ** 4 * c ** 2 + 7 * a ** 4 * c - 5 * a ** 4 + 5 * a ** 3 * c ** 4 + 25 * a ** 3 * c ** 3 + 33 * a ** 3 * c ** 2 + 4 * a ** 3 * c - 7 * a ** 3 + 7 * a ** 2 * c ** 4 + 8 * a ** 2 * c ** 3 - 51 * a ** 2 * c ** 2 - 33 * a ** 2 * c + 18 * a ** 2 - 18 * a * c ** 4 - 59 * a * c ** 3 - 8 * a * c ** 2 + 25 * a * c - 5 * a + 5 * c ** 4 + 18 * c ** 3 + 7 * c ** 2 - 5 * c
D = 5 * a ** 4 * c ** 4 - 7 * a ** 4 * c ** 3 - 18 * a ** 4 * c ** 2 - 5 * a ** 4 * c + 7 * a ** 3 * c ** 4 - 4 * a ** 3 * c ** 3 - 33 * a ** 3 * c ** 2 - 25 * a ** 3 * c - 5 * a ** 3 - 18 * a ** 2 * c ** 4 + 33 * a ** 2 * c ** 3 + 51 * a ** 2 * c ** 2 - 8 * a ** 2 * c - 7 * a ** 2 + 5 * a * c ** 4 - 25 * a * c ** 3 + 8 * a * c ** 2 + 59 * a * c + 18 * a + 5 * c ** 3 - 7 * c ** 2 - 18 * c - 5
J = -5 * a ** 4 * c ** 2 - 5 * a ** 4 * c * d - 18 * a ** 4 * c - 5 * a ** 4 * d ** 2 - 18 * a ** 4 * d - 7 * a ** 4 - 5 * a ** 3 * c ** 3 - 5 * a ** 3 * c ** 2 * d - 25 * a ** 3 * c ** 2 - 5 * a ** 3 * c * d ** 2 - 25 * a ** 3 * c * d - 33 * a ** 3 * c - 5 * a ** 3 * d ** 3 - 25 * a ** 3 * d ** 2 - 33 * a ** 3 * d - 4 * a ** 3 - 7 * a ** 2 * c ** 3 - 7 * a ** 2 * c ** 2 * d - 8 * a ** 2 * c ** 2 - 7 * a ** 2 * c * d ** 2 - 8 * a ** 2 * c * d + 51 * a ** 2 * c - 7 * a ** 2 * d ** 3 - 8 * a ** 2 * d ** 2 + 51 * a ** 2 * d + 33 * a ** 2 + 18 * a * c ** 3 + 18 * a * c ** 2 * d + 59 * a * c ** 2 + 18 * a * c * d ** 2 + 59 * a * c * d + 8 * a * c + 18 * a * d ** 3 + 59 * a * d ** 2 + 8 * a * d - 25 * a - 5 * c ** 3 - 5 * c ** 2 * d - 18 * c ** 2 - 5 * c * d ** 2 - 18 * c * d - 7 * c - 5 * d ** 3 - 18 * d ** 2 - 7 * d + 5
K = -5 * a ** 3 * c ** 3 - 18 * a ** 3 * c ** 2 - 7 * a ** 3 * c + 5 * a ** 3 - 5 * a ** 2 * b * c ** 3 - 18 * a ** 2 * b * c ** 2 - 7 * a ** 2 * b * c + 5 * a ** 2 * b - 5 * a ** 2 * c ** 4 - 25 * a ** 2 * c ** 3 - 33 * a ** 2 * c ** 2 - 4 * a ** 2 * c + 7 * a ** 2 - 5 * a * b ** 2 * c ** 3 - 18 * a * b ** 2 * c ** 2 - 7 * a * b ** 2 * c + 5 * a * b ** 2 - 5 * a * b * c ** 4 - 25 * a * b * c ** 3 - 33 * a * b * c ** 2 - 4 * a * b * c + 7 * a * b - 7 * a * c ** 4 - 8 * a * c ** 3 + 51 * a * c ** 2 + 33 * a * c - 18 * a - 5 * b ** 3 * c ** 3 - 18 * b ** 3 * c ** 2 - 7 * b ** 3 * c + 5 * b ** 3 - 5 * b ** 2 * c ** 4 - 25 * b ** 2 * c ** 3 - 33 * b ** 2 * c ** 2 - 4 * b ** 2 * c + 7 * b ** 2 - 7 * b * c ** 4 - 8 * b * c ** 3 + 51 * b * c ** 2 + 33 * b * c - 18 * b + 18 * c ** 4 + 59 * c ** 3 + 8 * c ** 2 - 25 * c + 5
L = a ** 3 + a ** 2 * b + 2 * a ** 2 + a * b ** 2 + 2 * a * b - a + b ** 3 + 2 * b ** 2 - b + 3
E=2*a**2+5*a-2
F=a**4-6*a**2+5*a-1
G=25*a**4+60*a**3-51*a**2-65*a+25
B=q/u
A1=(q-u)*(1+1/q)*(1+1/u)
A2=q**2-1/q**2-u**2+1/u**2+B**2-B**-2
A3minus=q**3-q**-3+u**3-u**-3-B**3+B**-3
A3plus=q**3-q**-3+u**3-u**-3+B**3-B**-3
I=(R(1,3),R(10,29)); I0=(R('0.3359'),R('0.342')); C0=(R(1,3),R('0.359'))
L0=(R('0.35843'),R('0.35844')); Q0=(R('2.7899'),R(3)); Q1=(R('2.9'),R(3)); U1=(R('2.7899'),R('2.851'))
def cert(P, box):
    variables=list(box)
    zs=s.symbols('z0:'+str(len(variables)))
    P=s.Poly(s.cancel(P).subs({v:lo+(hi-lo)*z for v,z,(lo,hi) in zip(variables,zs,box.values())}),*zs)
    return P.coeff_monomial(1)+sum(t for mon,t in P.terms() if any(mon) and t<0)
rows=[
 ('trace1', (1-A1)*q*u,{q:Q0,u:Q0},R(5)),
 ('trace2', (2-A2)*q**2*u**2,{q:Q0,u:Q0},R(31)),
 ('trace2small', (1-A2)*q**2*u**2,{q:(Q0[0],R('2.9')),u:Q0},R(13)),
 ('trace3lower',(A3minus-45)*q**3*u**3,{q:Q1,u:U1},R(415)),
 ('trace3upper',(52-A3plus)*q**3*u**3,{q:Q1,u:U1},R(1000)),
 ('-T',-T,{a:I},R(1,100)),
 ('-U',-U,{a:I},R(1,100)),
 ('-E',-E,{a:I},R(1,100)),
 ('F',F,{a:I},R(1,100)),
 ('G',G,{a:(I[0],I0[0])},R(1,1000)),
 ('Vprime',s.diff(V,a),{a:I},R(1)),
 ('D',D,{a:I0,c:C0},R(1,100)),
 ('J',J,{a:I0,c:C0,d:C0},R(1,100)),
 ('K',K,{a:I0,b:I0,c:L0},R(1,100)),
]
for name,P,box,claimed in rows:
    lower=cert(P,box)
    print(name,'=',lower,'; target',claimed,'pass',lower>claimed)
assert s.expand(N-N.subs(c,d)-(d-c)*J)==0
assert s.expand(N-N.subs(a,b)-(b-a)*K)==0
identity=(5*a*c**4+18*a*c**3+7*a*c**2-5*a*c+5*c**5+15*c**4+2*c**3+8*c**2+10*c-5)*V+(-3*a**3*c-3*a**3-13*a**2*c-13*a**2-10*a*c-10*a+5*c+5)*W
assert s.expand((1+a*c)*N-identity)==0
print("identity checks pass")

assert all(cert(P,box)>claim for _,P,box,claim in rows)
p1=(a*a+5*a-1)/(1-a*a)
p2=-(5*a**4+12*a**3+13*a-5)/(5*a*E)
p3=(25*a**6+125*a**5-10*a**4*b+469*a**4-25*a**3*b+720*a**3+10*a**2*b-469*a**2+125*a-25)/(T*U)
# Schur transforms of coefficient vectors; formal series division by constant.
def schur(coeffs):
    p=coeffs[0]
    den=[1-p*p]+[-p*t for t in coeffs[1:]]
    out=[]
    for i,num in enumerate(coeffs[1:]):
        out.append(s.cancel((num-sum(den[j]*out[i-j] for j in range(1,i+1)))/den[0]))
    return out
gg=[a,a*a+5*a-1,a**3+5*a*a+12*a-5,a**4+5*a**3+12*a*a+a*b-5*a-13]
for expect in (p1,p2,p3):
    gg=schur(gg)
    assert s.cancel(gg[0]-expect)==0
assert s.cancel(p3.subs(b,39)-1-5*a*V/(T*U))==0
assert s.cancel(p3.subs(b,40)-1-5*a*F/(T*U))==0
assert s.cancel(p3.subs(b,39)+1-E*G/(T*U))==0
v=-1
for p in (p3.subs(b,39),p2,p1,a):
    v=s.cancel((p-c*v)/(1-p*c*v))
assert s.cancel(v-N/D)==0
for p,x,lo,hi in [(V,a,R('0.34114'),R('0.34115')),(W,c,R('0.358434'),R('0.358435'))]:
    assert p.subs(x,lo)<0<p.subs(x,hi)
print("Schur parameters, composition and isolating intervals check exactly.")
# Additional rational scalar checks in the analytic proof.
assert R('0.358435')*R('2.7899')<1
assert 2*R('2.851')-2/R('2.851')>5
assert 2*R('2.7899')-2/R('2.7899')>4
H=q-1/q+u-1/u-q/u+u/q
M=q*q-q**-2-u*u+u**-2-8*(q-1/q+u-1/u)+56+6*(q/u-u/q)
point={q:R('3.87'),u:R('3.732')}
assert H.subs(point)==R(421430807,60178500)>7
assert M.subs(point)==R(3204006591895781,3621451862250000)<1
assert 2*R('3.732')-8-8/R('3.732')**2+6/R('3.87')>0
print("Additional exact scalar endpoint checks pass.")
