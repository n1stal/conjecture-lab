"""Exact finite checks for the set-wise 3-intersection theorem. Python 3 standard library."""
from fractions import Fraction as Q
from functools import lru_cache as cache
from math import comb, factorial, prod
from collections import Counter
import itertools

def partitions(n, m=None):
    if n == 0:
        yield ()
        return
    for a in range(min(n, n if m is None else m), 0, -1):
        for p in partitions(n-a, a):
            yield (a,) + p

def df(n):
    return prod(range(n, 0, -2))

def dimension(p):
    col = [sum(a > j for a in p) for j in range(p[0])]
    h = prod(a-j+col[j]-i-1 for i,a in enumerate(p) for j in range(a))
    f, r = divmod(factorial(sum(p)), h)
    assert r == 0
    return f

def d8(n):
    return comb(n,8)-comb(n,7)

@cache(None)
def hooks(lam):
    return {(i,j):(2*(a-j-1)+sum(b>j for b in lam[i+1:])+1,
                   2*(a-j-1)+sum(b>j for b in lam[i+1:])+2)
            for i,a in enumerate(lam) for j in range(a)}

@cache(None)
def remove(lam):
    """d/dp1 J_lam = sum of c J_mu. J is the integral Jack at alpha=2."""
    h = hooks(lam)
    out = []
    for i,a in enumerate(lam):
        if i+1 < len(lam) and lam[i+1] == a:
            continue
        mu = tuple(x-(t==i) for t,x in enumerate(lam) if x-(t==i))
        g = hooks(mu)
        # Equivalent simplified row/column product from the Jack Pieri identity.
        c = Q(1)
        for j in range(a-1):
            c *= Q(h[i,j][1], g[i,j][1])
        for t in range(i):
            c *= Q(h[t,a-1][0], g[t,a-1][0])
        assert c > 0
        out.append((mu,c))
    assert sum(c for _,c in out) == sum(lam)
    return tuple(out)

@cache(None)
def theta(lam,t):
    """Coefficient of p_(k-t) p_1^t, used only with k-t>=2."""
    if t == 0:
        return Q(prod(2*j-i for i,a in enumerate(lam) for j in range(a)
                      if (i,j)!=(0,0)))
    return sum(c*theta(mu,t-1) for mu,c in remove(lam))/t

def content(lam):
    return sum(2*j-i for i,a in enumerate(lam) for j in range(a))

def theta2(lam):
    """Coefficient of p_(k-2) p_2, k>=6, by double commutator."""
    E = content(lam)
    return sum(c*d*(E-2*content(mu)+content(rho))*theta(rho,0)
               for mu,c in remove(lam) for rho,d in remove(mu))/2

def weights(k):
    return (Q((k-3)*(7*k-10),30*df(2*k-4)),
            -Q(2*(k*k-10*k+15),15*df(2*k-4)),
            Q(2*(k-5),5*df(2*k-6)))

small = {
    # coefficient order: (k), (k-1,1), (k-2,1,1), (k-2,2)
    6:(Q(1,960),Q(11,720),-Q(1,90),Q(7,720)),
    7:(Q(1,1440),Q(3,2240),Q(1,5040),Q(19,20160)),
    8:(Q(1,25600),Q(13,57600),-Q(1,14400),Q(11,57600)),
    9:(Q(31,5529600),Q(7,388800),Q(13,12441600),Q(419,24883200)),
    10:(Q(1,2580480),Q(1,645120),Q(0),Q(1,645120)),
}

def valency(k,p):
    z = prod(a**m*factorial(m) for a,m in Counter(p).items())
    return Q(2**(k-len(p))*factorial(k),z)

def allowed(p):
    sums={0}
    for a in p:
        sums |= {s+a for s in sums}
    return 3 not in sums

def coeffs(lam,k):
    z = tuple(theta(lam,t) for t in range(3))
    return z + (theta2(lam),) if k in small else z

def degree(k):
    return Q((2*k-1)*(2*k-3)*(2*k-5),15)-1

def ev(lam,k):
    return sum(a*b for a,b in zip(small.get(k,weights(k)),coeffs(lam,k)))

def check_spectrum(k):
    rel=[(k,),(k-1,1),(k-2,1,1)]
    if k in small:rel += [(k-2,2)]
    assert all(allowed(p) for p in rel)
    ps = list(partitions(k))
    tab = {l:coeffs(l,k) for l in ps}
    assert tab[(k,)] == tuple(valency(k,p) for p in rel)
    ds = {l:dimension(tuple(2*a for a in l)) for l in ps}
    T = df(2*k-1)
    assert sum(ds.values()) == T
    # Extra normalization controls: orbital matrices are orthogonal under trace.
    for i,p in enumerate(rel):
        assert sum(ds[l]*tab[l][i] for l in ps) == 0
        for j,q in enumerate(rel):
            assert sum(ds[l]*tab[l][i]*tab[l][j] for l in ps) == (T*valency(k,p) if p==q else 0)
    vals={l:sum(a*b for a,b in zip(small.get(k,weights(k)),tab[l])) for l in ps}
    assert vals[(k,)] == degree(k)
    assert min(vals.values()) == -1
    lowest={l for l,v in vals.items() if v==-1}
    special={(k-1,1),(k-2,2),(k-3,3)}
    assert special <= lowest
    if k>=11:assert lowest==special
    print('spectrum', k, len(ps), 'd=',str(degree(k)), 'min=-1 eigenspaces=',sorted(lowest))
    return len(ps)

def cshift(coeff,s):
    """Coefficient list ascending after replacing x by x+s."""
    return [sum(c*comb(i,j)*s**(i-j) for i,c in enumerate(coeff)if i>=j)
            for j in range(len(coeff))]

def trace_raw(k):
    a,b,c=weights(k)
    return df(2*k-1)*(a*a*df(2*k-2)+b*b*k*df(2*k-4)+c*c*comb(k,2)*df(2*k-6))

def brute_valencies(k):
    """Actual matching unions vs base matching, independent of hooks/characters."""
    def matchings(S):
        if not S:
            yield {}
            return
        a=S[0]
        for j,b in enumerate(S[1:],1):
            for m in matchings(S[1:j]+S[j+1:]):
                yield dict(m,**{})|{a:b,b:a}
    cnt=Counter()
    for m in matchings(tuple(range(2*k))):
        seen=set();p=[]
        for a in m:
            if a in seen:continue
            stack=[a];z=0
            while stack:
                b=stack.pop()
                if b in seen:continue
                seen.add(b);z+=1;stack.extend([b^1,m[b]])
            p.append(z//2)
        cnt[tuple(sorted(p,reverse=True))]+=1
    assert cnt=={p:valency(k,p) for p in partitions(k)}
    print('actual matching unions',k,sum(cnt.values()),'shapes',len(cnt))

def main():
    # Dimension bound induction bases.
    for n in (30,31):
        ps=[p for p in partitions(n) if max(p[0],len(p))<=n-8]
        assert min(dimension(p) for p in ps)==d8(n)
        print('dimension base',n,len(ps),'min',d8(n))
    # Coefficient-positive factors of induction and trace ratio polynomials.
    assert min(cshift([-1904,607,-48,1],32))>0
    assert min(cshift([41400,-199500,40150,324539,-281421,89635,-13081,774],26))>0
    assert trace_raw(26)<d8(52)
    print('trace threshold ratio',str(trace_raw(26)/d8(52)))
    count=sum(check_spectrum(k) for k in range(6,26))
    print('total exact spectral shapes',count)
    brute_valencies(5)
    brute_valencies(6)
    print('PASS')
if __name__=='__main__':main()
