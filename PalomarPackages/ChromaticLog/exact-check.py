#!/usr/bin/env python3
from fractions import Fraction
def add(a,b):
    return tuple(u+v for u,v in zip(a,b))
def mul(a,b):
    return (a[0]*b[0],a[1]*b[0]+a[0]*b[1],
            a[2]*b[0]+2*a[1]*b[1]+a[0]*b[2])
def cube(a):
    return mul(mul(a,a),a)
a,b=(1,0,0),(0,0,0)
for _ in range(32):
    a,b=mul((-13,1,0),b),add(mul((12,0,0),a),mul((-25,1,0),b))
t=add(mul((-12,12,0),cube(a)),mul(mul((-1,1,0),(-13,1,0)),cube(b)))
D=t[0]*t[2]-t[1]**2
assert t[0]<0 and D>0
v=Fraction(144*D,t[0]**2)
assert 1<v<2
print("T0 =",t[0])
print("T1 =",t[1])
print("T2 =",t[2])
print("D =",D)
print("Exact curvature:",v)
print("The curvature lies strictly between 1 and 2.")
