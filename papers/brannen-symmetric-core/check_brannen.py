"""Private independent checker: simplex-core projection-volume inequality.
Runs with stock Python 3; no dependencies, no floating point in any decision.
"""
from fractions import Fraction as F
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, factorial, prod

def core(d):
    v=F(sum((-1)**j*comb(d+1,j)*(d+1-2*j)**d
            for j in range((d+1)//2+1)),factorial(d))
    return (d+1)*F(d,d+1)**d*v

def cross(d):
    rows=[(1,)+x for x in product((-1,1), repeat=d-1)]
    signs=[(p,(-1)**sum(x>y for i,x in enumerate(p) for y in p[i+1:]))
           for p in permutations(range(d))]
    count=Counter(abs(sum(s*prod(m[j][p[j]] for j in range(d))
                          for p,s in signs)) for m in combinations(rows,d))
    return count,F(sum(z*n for z,n in count.items())*2**d,factorial(d-1)**d)/F(2**d,factorial(d))**(d-1)

@lru_cache(None)
def layer(t,k):
    if k==0: return {0:1}
    p=layer(t,k-1)
    return {s:sum(p.get(s-i,0) for i in range(-t,t+1)) for s in range(-k*t,k*t+1)}

def volume(g,facet=None):
    k=sum(g)-2-int(facet is not None)
    def population(t):
        A=[layer(t,a-(i==facet)) for i,a in enumerate(g)]
        return sum(prod(m.get(s-(t if i==facet else 0),0) for i,m in enumerate(A))
                   for s in range(-min(g)*t,min(g)*t+1))
    v=[population(t) for t in range(k+3)]
    for _ in range(k): v=[b-a for a,b in zip(v,v[1:])]
    assert len(set(v))==1
    return F(v[0],factorial(k))

def section(g):
    d=sum(g)-2; v=volume(g); u=[volume(g,i) for i in range(3)]
    assert 2*sum(a*b for a,b in zip(g,u))==d*v
    r=2**d*prod(b**a for a,b in zip(g,u))*sum(F(g[i]*g[j],u[i]*u[j]) for i,j in combinations(range(3),2))/v**(d-1)
    return v,u,r

if __name__=='__main__':
    for d,counts,expected in [(4,{0:12,8:56,16:2},F(20)),(5,{0:1360,16:2672,32:320,48:16},F(21875,512))]:
        c,r=cross(d);assert dict(c)==counts and r==expected and r>core(d);print(d,dict(c),r,'>',core(d))
    for g in [(2,2,2),(2,2,3),(2,3,3),(3,3,3),(3,3,4),(3,4,4)]:
        d=sum(g)-2;v,u,r=section(g);assert (r>core(d))==(d>=6);print(d,g,'v',v,'u',list(map(str,u)),'R',r,'gap',r-core(d))
    # Proper products of smaller reference cores; equality does not count.
    optimal={1:(F(2),(1,))}
    for d in range(2,27):
        r,split=max((optimal[i][0]*optimal[d-i][0],optimal[i][1]+optimal[d-i][1]) for i in range(1,d))
        assert (r>core(d))==(d>=10)
        optimal[d]=max((r,split),(core(d),(d,)));print('core-product',d,split,'beats?',r>core(d))
    for d in range(2,30):
        assert (2**d*F(9,8)**(d//3)>core(d))==(d>=27)
    assert F(30,31)**30<F(19,50) and F(9,8)**20>F(19,50)**2*66 and F(9,8)**2>F(12,11)
    print('Henk + Ball threshold holds from 27; all exact checks passed.')
