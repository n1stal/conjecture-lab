#!/usr/bin/env python3
"""Exact integer certificate for seven-qubit EB Pauli nonstabilizer output."""
from fractions import Fraction
U=[
 -10,-5,-9,-8,-9,-10,-10,9, -7,10,9,-8,8,10,-8,-10,
 8,7,-10,8,-11,-7,6,8, -11,6,9,-8,-11,-10,-9,-10,
 6,8,-10,10,-10,-7,-9,-9, 9,-8,-8,-6,6,11,8,10,
 10,-10,-11,-12,10,11,-7,-10, -10,11,-8,9,10,8,-7,9,
 8,9,-6,8,-11,-9,10,-7, 9,-9,10,3,8,-9,-9,8,
 10,-9,-6,8,9,9,-12,-8, 11,-11,10,-10,-10,9,6,7,
 9,8,8,9,9,-8,-10,7, 10,-10,8,12,3,-9,8,5,
 -9,2,-9,10,-9,11,-10,-9, -9,-7,-8,6,-6,10,-7,-10]
D=128
def chi(x,y):return (-1)**((x&y).bit_count()%2)
def walsh(u):return [sum(chi(x,y)*u[y] for y in range(D)) for x in range(D)]
def butterfly(u):
 a=u.copy();h=1
 while h<len(a):
  for i in range(0,len(a),2*h):
   for j in range(i,i+h):a[j],a[j+h]=a[j]+a[j+h],a[j]-a[j+h]
  h*=2
 return a
assert len(U)==D
H=walsh(U)
assert H==butterfly(U)
assert walsh(H)==[D*u for u in U]
S=sum(u*u for u in U);U4=sum(u**4 for u in U);H4=sum(h**4 for h in H)
assert(S,U4,H4)==(10028,887384,14593487872)
assert sum(h*h for h in H)==D*S
M=Fraction(D*D*U4+H4-2*D*S*S,D*S*S)
assert M==Fraction(143887,546526)
L,K=58+13*M,44-2*M
assert L>0 and K>0 and L*L<2*K*K
R,T=0,0
for x in range(D):
 for z in range(D):
  A,B=chi(x,z)*U[x],H[z];E,F=D*A*A+B*B,A*B
  R+=E*(E-24*F);T+=16*F*(E-24*F)
assert(R,T)==(6324944052224,-4476645457920)
assert R==(D-24)*(D*D*U4+H4)+2*D*D*S*S
assert T==16*(D*D*U4+H4-24*D*S*S)
assert R>0 and T<0 and R*R<2*T*T
assert 2*T*T-R*R==75791848067779342106624
print('PASS',S,U4,H4,M,R,T,2*T*T-R*R)
