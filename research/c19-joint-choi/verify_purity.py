#!/usr/bin/env python3
"""Independent standard-library exact integer-polynomial verification."""
def add(a,b):
    return [ (a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
             for i in range(max(len(a),len(b))) ]
def scale(a,c):return [c*t for t in a]
def sub(a,b):return add(a,scale(b,-1))
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,t in enumerate(a):
        for j,u in enumerate(b):c[i+j]+=t*u
    return c
def mon(k):return [0]*k+[1]
def power_sum(es):
    a=[0]
    for e in es:a=add(a,mon(e))
    return a
def trim(a):
    while len(a)>1 and a[-1]==0:a.pop()
    return a
B=power_sum(range(7));A=power_sum(2*e for e in range(7))
y,z=mon(4),mon(5)
C=add(sub(mul(A,sub(sub(scale(B,2),y),z)),mul(mul(B,B),add(y,z))),
      scale(mul(mul(B,y),z),2))
relation=[1,1,2,2,2,1,1] # q^10 equals this lower polynomial
for i in range(len(C)-1,9,-1):
    c=C[i]
    for j,a in enumerate(relation):C[i-10+j]+=c*a
    C[i]=0
assert trim(C)==[4,2,8,6,10,6,10,2,6]
# Full rank identity after q=(1+x+x²)/x⁵. A=A0/x^4, B=B0/x².
g=[1,1,1]
B0=add(mul(power_sum([0,1]),mon(2)),g)
A0=add(mul(power_sum([0,2]),mon(4)),mul(g,g))
Y=add(mon(5),g)  # x^3(y1+y2)
U=add(scale(mul(mon(1),B0),2),Y)
lhs=sub(sub(mul(A0,U),mul(mul(B0,B0),Y)),
        scale(mul(mul(B0,mon(4)),g),2))
rhs=mul(sub(g,mon(5)),[0,2,2,4,2,2])
assert trim(sub(lhs,rhs))==[0]
for h in range(1,7):
    L=4**(h-1)
    for j,ts in [(2*L,[0,L,2*L+1,3*L+1]),(3*L,[0,L,2*L,3*L+1])]:
        exps=[a+t for a in range(L) for t in ts]
        assert len(exps)==len(set(exps))==4*L
        assert set(exps)==set(range(4*L+1))-{j}
assert sorted(a+b for a in [0,1] for b in [0,2,5])==[0,1,2,3,5,6]
assert sorted(a+b for a in [0,2] for b in [0,1,4])==[0,1,2,3,4,6]
print("PASS exact polynomial purity identities and illustrative direct Minkowski checks")
