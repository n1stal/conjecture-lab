from random import Random
from itertools import product
from math import gcd
rng=Random(20261229)
def image(A,F,p):
    mask=(1<<p)-1
    v=1
    for f in F:
        w=0
        for a in A:
            j=f*a%p
            w|=v<<j | v>>(p-j)
        v=w&mask
    return v
pairs=[((1,2,3),(1,-2,4)),((1,-2,4),(1,2,3)),((1,1,1),(1,1,-1)),((1,1,-1),(1,1,1)),((1,1,-1,-1),(1,1,1,1)),((1,1,1,1),(1,1,-1,-1))]
for F,G in pairs:
    found=None
    for p in (23,31,43,61,83,101,127,167,251):
        mask=(1<<p)-1;junk=(1<<1)|(1<<(p-1))
        for trial in range(40):
            A=[]; pool=list(range(p));rng.shuffle(pool)
            for x in pool:
                if image(A+[x],G,p)&junk==0: A.append(x)
            if image(A,F,p)==mask and image(A,G,p)==mask^junk:
                found=(p,sorted(A));break
        if found:break
    if not found:print(F,G,'no bounded fixture'); continue
    p,A=found; free={sum(u*v for u,v in zip(F,x))%p for x in product(A,repeat=len(F))}; holes=set(range(p))-{sum(u*v for u,v in zip(G,x))%p for x in product(A,repeat=len(G))}; assert len(free)==p and holes=={1,p-1}
    print(F,G,'q=',p,'C=',A,'holes independently verified')
