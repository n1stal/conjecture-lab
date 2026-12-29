from math import comb
from random import Random
from itertools import product
rng=Random(170)
def count(M,d):
    return sum(any(x<=a and y<=b and d-x-y<=c for a,b,c in M) for x in range(d+1) for y in range(d-x+1))
N=0
for m in range(1,9):
 e=150*m
 A=[(66*m,42*m,42*m),(30*m,30*m,90*m),(20*m,20*m,110*m)]
 # Test bounded random subsets of the allowed padding; previous independent test also covers full shadow.
 extra=[(i,j,e-i-j) for i in range(30*m+1) for j in range(30*m+1) if (i,j,e-i-j) not in A]
 for t in (3,7):
  M=A+rng.sample(extra,t-3)
  for k in range(40*m+1,41*m+1):
   h=[count(M,e-l) for l in (k+1,k,k-1)]
   W=(30*m+1)**2
   assert h==[W+comb(l+2,2) for l in (k+1,k,k-1)]
   assert h[0]*h[2]-h[1]**2==W-comb(k+2,2)>0
   N+=1
print('PASS',N,'consecutive log-convex triples, m=1..8, types 3 and 7')
