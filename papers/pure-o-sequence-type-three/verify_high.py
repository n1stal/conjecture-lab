from math import comb
from itertools import combinations
def box(a,d):
 if d<0:return 0
 # Coefficient in product of true geometric sums; no assumed plateau or rectangle.
 h=[1]+[0]*d
 for cap in a:
  prefix=[0]
  for x in h:prefix.append(prefix[-1]+x)
  h=[prefix[i+1]-prefix[max(0,i-cap)] for i in range(d+1)]
 return h[d]
def count(M,d):
 return sum((1 if j%2 else -1)*box(tuple(map(min,zip(*S))),d)
            for j in range(1,len(M)+1) for S in combinations(M,j))
N=0
for r in range(4,8):
 for L in (3,8,16):
  V=r*L+1;e=6*r*L+6
  F=(V,V,e-2*V)+(0,)*(r-3)
  B=(L,)*(r-1)+(e-(r-1)*L,)
  E=(1,)*(r-1)+(e-r+1,)
  for M in ((F,B),(F,B,E)):
   W=(L+1)**(r-1)
   for k in ((r-1)*L+1,r*L,r*L-1):
    h=[count(M,e-j) for j in (k+1,k,k-1)]
    assert h==[W+comb(j+2,2) for j in (k+1,k,k-1)]
    assert h[0]*h[2]-h[1]**2==W-comb(k+2,2)
    N+=1
print('PASS',N,'independent generating-function checks in codimensions 4..7, types 2 and 3')
