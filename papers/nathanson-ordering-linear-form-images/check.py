"""Finite diagnostics only. Fixed search order, integer bitsets + independent Cartesian oracle."""
from itertools import product, permutations

def seq(mask, q):
    return [i for i in range(q) if (mask>>i)&1]

def img(A,f,q):
    b=1
    for v in f:
        c=0
        for a in A:
            shift=v*a%q
            c |= (b<<shift) | (b>>(q-shift))
        b=c&((1<<q)-1)
    return b

def brute(A,f,q=None):
    if q is None:
        return {sum(a*c for a,c in zip(x,f)) for x in product(A, repeat=len(f))}
    return {sum(a*c for a,c in zip(x,f))%q for x in product(A, repeat=len(f))}

def modw(q, forms, holes):
    goals=[((1<<q)-1)^sum(1<<(j%q) for j in set(x)) for x in holes]
    for m in range(1,1<<q):
        A=seq(m,q)
        if all(img(A,f,q)==z for f,z in zip(forms,goals)):
            assert all(brute(A,f,q)==set(range(q))-{j%q for j in d} for f,d in zip(forms,holes))
            return A
    return None

forms=[(1,1,1),(1,1,-1),(1,2,-1)]
for h in (2,3,4):
    q=7
    fs={2:[(1,-1),(1,1),(2,1)],3:forms,4:[(1,1,-1,-1),(1,-1,1,2),(2,3,-4,-1)]}[h]
    for m in range(1,1<<q):
        A=seq(m,q)
        for f in fs: assert set(seq(img(A,f,q),q))==brute(A,f,q)
print('Independent bitset vs Cartesian: 1,143 subset/form checks, h=2,3,4, q=7')
for h, fs in [(2,[(1,-1),(2,1)]),(3,[(1,1,1),(1,1,-1)]),(3,[(1,2,3),(1,-2,4)]),(4,[(1,1,-1,-1),(1,1,1,1)])]:
    for ff in [fs,fs[::-1]]:
        for q in (7,11,13,17):
            A=modw(q,ff,[[],[-1,1]])
            if A:
                print('modular witness',q,ff,'A=',A,'images sizes',q,q-2); break
        else: print('no SMALL modular witness, not a disproof',ff)
# Ordinary ternary simultaneous rank orders by direct enumeration; no use of modular arithmetic.
ranks={}
for n in range(4,17):
    for m in range(1<<(n-1)):
        A=(0,)+tuple(j+1 for j in range(n-1) if m&(1<<j))+(n,)
        def intimg(f):
            acc={0}
            for c in f: acc={a*c+t for a in A for t in acc}
            return acc
        lens=tuple(len(intimg(f)) for f in forms)
        if len(set(lens))==3:
            perm=tuple(sorted(range(3),key=lambda j:-lens[j]))
            if perm not in ranks:
                assert lens==tuple(len(brute(A,f)) for f in forms)
                ranks[perm]=(A,lens)
        if len(ranks)==6: break
    if len(ranks)==6: break
print('plain integer orders witnessed through diameter',n,':',ranks)
# Forbidden negative controls: equivalent forms, forced zero, forced +/- symmetry
for m in range(1,1<<7):
    A=seq(m,7)
    assert img(A,(1,1,-1,-1),7)&1
    assert img(A,(1,2,-1),7).bit_count()==img(A,(1,-2,-1),7).bit_count()
    b=img(A,(1,-1),7)
    assert all(bool(b&(1<<x))==bool(b&(1<<(-x%7))) for x in range(7))
print('381 negative controls passed')
