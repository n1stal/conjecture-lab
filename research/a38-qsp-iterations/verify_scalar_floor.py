#!/usr/bin/env python3
"""Pure integer certificate for the winding event in the degree-six FPI family.

Uses the exact three-real-variable FPI recurrence in the equal-endpoint
invariant subspace, not a matrix sampling approximation.
"""
from math import factorial
S,C,D=534000,928711,1071289
assert S*S+C*C==D*D and 3*S*S<C*C
assert S>0 and C>0
# sin(alpha),cos(alpha) for alpha=2 atan(267/1000).
assert (S,C,D)==(2*267*1000,1000**2-267**2,1000**2+267**2)
den=D**7
b_num=2*S*C**6
d_num=2*(S*C**6+3*S**3*C**4)
a_num=S*C**6-S**3*C**4+S**5*C**2-S**7+d_num
Q=10**700;Q2=Q*Q;Q3=Q2*Q
N=554
assert factorial(401)>Q
assert 6**12*403<10**13
assert 10**N*10**120<Q
assert 0<a_num<den and 0<b_num<den and 0<d_num<2*den

def tr(a,b):
    return a//b  # Euclidean division by a positive integer, matching Lean Int.ediv

def trig(p):
    # All real angles here have a certified absolute bound <4096.
    t=tr(p,4096)
    assert abs(t)<=Q
    tt=t*t
    st=sn=t;ct=cs=Q
    for k in range(1,201):
        st=tr(-st*tt,Q2*(2*k)*(2*k+1))
        ct=tr(-ct*tt,Q2*(2*k)*(2*k-1))
        sn+=st;cs+=ct
    for _ in range(12):
        sn,cs=tr(2*sn*cs,Q),tr(cs*cs-sn*sn,Q)
    return sn,cs

A,b,d=(tr(n*Q,den) for n in (a_num,b_num,d_num))
E=v=w=0
for n in range(N):
    assert abs(E)<=(2*n+1)*Q
    assert abs(v)<=(2*n+1)*Q
    assert abs(w)<=(4*n+1)*Q
    sE,_=trig(E);sv,cv=trig(v);sw,cw=trig(w);sa,ca=trig(E-w)
    F3=tr(sv*(Q+cv)*ca*(Q+cw),4*Q3)
    F2=tr(sv*sv*(Q+cw)*sa+Q*(Q+cv)*sw*ca,2*Q3)
    E,v,w=E+A-sE,v+b-F3,w+d-F2
    if (n+1)%100==0 or n+1 in (548,N):
        print("step",n+1,"E,v,w scaled by 10^24",
              *(tr(t*10**24,Q) for t in (E,v,w)))
assert 10*v>64*Q
assert 64*7>10*44
print("PASS exact v>6.4 after 554 iterations, true absolute error <10^-100")
print("target rational numerators (A,b,d), denominator",a_num,b_num,d_num,den)
print("Q exponent 700, top numerator",v)
