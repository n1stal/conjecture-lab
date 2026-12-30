"""Finite gate for the spherical d+3 theorem. Python >= 3.8, standard library.
F(z) computed by actual polynomial multiplications of Fang's transfer matrices.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import comb, prod
import json

def add(a,b,mult=1):
    return [x + mult*y for x,y in zip(a + [0]*max(0,len(b)-len(a)),
                                      b + [0]*max(0,len(a)-len(b)))]
def tr_poly(beta):
    a,b,c,d=[1],[0],[0],[1]
    for k in beta:
        a,b,c,d=add([0]+[k*x for x in a],c,-1),add([0]+[k*x for x in b],d,-1),a,b
    f=add(a,d)
    assert all(v==0 for v in f[::2]) and f[1]!=0
    return tuple(v*(1 if f[1]>0 else -1) for v in f[1::2])
def cs(n,k):
    for cuts in combinations(range(1,n),k-1):
        a=(0,)+cuts+(n,)
        yield tuple(y-x for x,y in zip(a,a[1:]))
def bern(p,x):
    n=len(p)-1
    return [sum(Q(comb(k,i),comb(n,i))*p[i]*x**i for i in range(k+1))
            for k in range(n+1)]
out={}
for n in range(6,20):
    d=n-3
    g=prod(Q((a+1)**(a+1),a**a) for a in ((d+i)//3 for i in range(3)))*Q(d,n)**d
    m=max(Q(400*n**3,11449),Q(n*(n*n-5),27))
    if n not in (7,8):
        assert g-m>Q(1,5)
        out[n]={"coarse_margin":str(g-m)}
    else:
        z=Q(n)/g
        polys={tr_poly(b) for k in range(5,n+1,2) for b in cs(n,k)}
        count=sum(comb(n-1,k-1) for k in range(5,n+1,2))
        assert (count,len(polys))=={7:(16,4),8:(42,6)}[n]
        vals=[c for p in polys for c in bern(p,z)]
        assert min(vals)>0
        out[n]={"threshold":str(z),"ordered_compositions":count,
                "polynomials":sorted(polys),"minimum_bernstein":str(min(vals))}
print(json.dumps(out, indent=2))
