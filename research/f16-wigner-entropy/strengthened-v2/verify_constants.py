#!/usr/bin/env python3
"""Exact rational checks in the F16 gap proof. Not a proof of analytic lemmas."""
from fractions import Fraction as Q

# Elementary log and scalar rounding bounds.
assert Q(56,81)>Q(11,16)
assert Q(56,81)-Q(1,2)>Q(3,16)
assert Q(5,8)>0    # minimum numerator in the cubic atanh estimate
assert 5*Q(7,10)**2-2*Q(7,10)-1>0
assert 5*Q(71,100)**2-12*Q(71,100)+6>0
assert 12*(1-Q(71,100))**2>1

# Shannon, every m >= 2.
D=Q(1,960)
assert Q(53,1000)**2>Q(8,3)*D
assert Q(3,2)**2>2
assert Q(53,1000)+Q(3,2)*D<Q(11,200)
eta=Q(11,200)**2/(1-Q(11,200))
assert eta==Q(121,37800)
assert Q(57,1000)**2>eta
z=1+Q(8,3)*D
assert z==Q(361,360)
ab=Q(32,3)*D
assert ab==Q(1,90)
assert Q(19,360)**2==Q(8,3)*z*D
d=Q(19,360)+Q(16,3)*D
assert d==Q(7,120)
assert (d+ab)/2==Q(5,144)
tv=d+ab+2*D+Q(57,1000)
assert tv<Q(129,1000)
k=z/(1-D)
assert k==Q(2888,2877)<Q(251,250)
r=Q(121,100)
assert Q(129,1000)/(1-Q(251,250)/r)<Q(379,500)
assert (r*r+r/4)/2==Q(8833,10000)<Q(47,50)**2
assert (1-Q(47,50))/2*(1-Q(379,500))>2*eta

# One-mode separate single-shift proof.
assert Q(17,80)**2>Q(2,45)
assert Q(1,160)**2>Q(2,240**2)
assert Q(17,80)+Q(1,160)==Q(7,32)<Q(9,40)*Q(499,500)**2
assert (1-D)>Q(499,500)
assert Q(13,200)*Q(151,160)>Q(9,160)
r_one=Q(187,200)**2-Q(9,40)*(2+Q(9,160))
assert r_one==Q(65851,160000)>Q(2,5)
assert 2*Q(2,5)*(1-Q(2,5))==Q(12,25)>Q(27,40)**2

# All-mode Rényi.
D=H=Q(1,4000)
assert Q(39,1000)**2>6*H
assert Q(39,1000)+Q(3,2)*D<Q(1,25)
eta=Q(1,25)**2/(1-Q(1,25))
assert eta==Q(1,600)<Q(41,1000)**2
z=1+6*H
assert z==Q(2003,2000)
assert Q(39,1000)**2>6*z*H
d=Q(39,1000)+12*H
assert d==Q(21,500)
ab=24*H
assert ab==Q(3,500)
assert d+ab+2*D+Q(41,1000)<Q(9,100)
assert z/(1-D)==Q(4006,3999)<Q(501,500)
r=Q(23,20)
assert Q(9,100)/(1-Q(501,500)/r)<Q(7,10)
assert (r*r+r/2)/2==Q(3795,4000)<Q(39,40)**2
assert (1-Q(39,40))/2*(1-Q(7,10))>2*eta
assert Q(1,960)>2*Q(1,4000)
print("PASS all F16 exact scalar and final-contradiction rational checks")
