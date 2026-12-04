#!/usr/bin/env python3
"""Exact rational certificate for the finite three-mode witness.
This checks scalar estimates only, not the analytical quantum proof."""
from fractions import Fraction as Q
a=[25881,50000,70710,86602,96592]
b=[13166,35354,59459,80591,94931]
assert 141421**2<2*10**10<141422**2
assert 173205**2<3*10**10
assert 244948**2<6*10**10
assert Q(244948-141422,4)>=25881
assert Q(141421,2)>=70710
assert Q(173205,2)>=86602
assert Q(244948+141421,4)>=96592
for x,y in zip(a,b):
    gap=x**3-100000*y*y
    assert gap>0
    print("sine 3/2 square gap:",gap)
mean=Q(2*sum(b)+100000,1200000)
assert mean==Q(667002,1200000)
s,R=100,10**40
eps=Q(88*s**13,R)
eta=Q(384*s**14,R**2)
assert Q(22,7)/2*eps+Q(22,7)*eta<Q(1,10**8)
ratio=4*Q(141421,10**5)*mean/Q(22,7)*Q(9998,10001)*Q(99999999,100000000)
assert ratio>1
rawdiff=4*141421*667002*7*9998*99999999-22*100000*1200000*10001*100000000
assert rawdiff==394251866302017271152>0
assert len({3**i+3**j for i in range(12) for j in range(i,12)})==78
print("final exact raw rational gap:",rawdiff)
print("PASS scalar certificate (no numerical approximation)")
