from math import comb
from itertools import product
from random import Random
rng=Random(170)
def count(M,d):
    return sum(any(x<=a and y<=b and d-x-y<=c for a,b,c in M) for x in range(d+1) for y in range(d-x+1))
def family(n):
    k,e=4*n+1,14*n+6
    M=[(e-2*(k+1),k+1,k+1),(3*n,3*n+1,e-6*n-1),(2*n,2*n,e-4*n)]
    W=(3*n+1)*(3*n+2)
    extra=[(i,j,e-i-j) for i in range(3*n+1) for j in range(3*n+2) if (i,j,e-i-j) not in M]
    return k,e,M,W,extra
N=0
for n in range(1,13):
    k,e,A,W,ext=family(n)
    for t in (3,4, min(9,len(ext)+3),len(ext)+3):
        M=A+rng.sample(ext,t-3); triple=[count(M,e-j) for j in (k+1,k,k-1)]
        assert all(triple[i]==W+comb(k+3-i,2) for i in range(3))
        assert triple[0]*triple[2]-triple[1]**2==n*n-n-1
        N+=1
        if n==2 and t==3:print('EXAMPLE',M,triple,triple[0]*triple[2]-triple[1]**2)
k,e,A,W,ext=family(2)
for i in [1,2]: 
    h=[count(A[:i]+A[i+1:],d) for d in range(e+1)]
    assert all(h[d]**2>=h[d-1]*h[d+1] for d in range(1,e))
print('PASS',N,'direct three-rank tests including n=1 negative control; two corner-deletions log-concave globally')
