#!/usr/bin/env python3
"""Transparent deterministic implementation of the local delayed-query rule.

This file is explanatory, not the proof. The all-d theorem and exact
probability law are established by the accompanying Lean source.
"""
from fractions import Fraction
from itertools import product

def lift_index(r, i, b):
    return 2*r-1-i if b else i

def mate(size, start, x, i):
    if (start+i) % 2 == x:
        return i+1 if i+1 < size else i
    return i-1 if i > 0 else i

def label(d, start, i):
    z = 0 if i == 0 else ((i+1)//2 if i % 2 else d-i//2)
    return (-z if start % 2 else z) % d

def alice(d, x, query):
    """Only query(label,input) accesses a local PR output."""
    assert d >= 2 and x in (0, 1)
    n, r, i = 0, 1, 0
    delayed = None                    # (label, bit at lower endpoint)
    while True:
        cut = (2*r) % d
        if delayed is None:
            if i+1 == r and i % 2 == x:
                delayed = (n, 0)      # new middle join
            else:
                i = lift_index(r, i, query(n, 0))
                if i >= cut:
                    return n+1, label(d, cut, i-cut)
                n, r = n+1, cut
                continue
        else:
            t, lo = delayed
            if query(n, 0):
                i, lo = 2*r-2-i, lo ^ 1
            delayed = (t, lo)
        t, lo = delayed
        if i+1 < cut:
            n, r = n+1, cut
            continue
        both_accepted = int(cut <= i)
        if query(t, both_accepted) != lo:
            i += 1
        delayed = None
        if i >= cut:
            return n+1, label(d, cut, i-cut)
        n, r = n+1, cut

def bob(d, y, query):
    """Bob's local query order is increasing and all inputs equal y."""
    n, r, i = 0, 1, 0
    while True:
        i = lift_index(r, i, query(n, y))
        cut = (2*r) % d
        if i >= cut:
            j = i-cut
            return n+1, label(d, cut, mate(d, cut, 0, j) if y else j)
        n, r = n+1, cut

def accepted_groups(d, max_depth):
    residual = [()]
    for n in range(1, max_depth+1):
        lifted = [w+(0,) for w in residual] + [w+(1,) for w in reversed(residual)]
        cut = len(lifted) % d
        residual, accepted = lifted[:cut], lifted[cut:]
        assert len(residual) == pow(2, n, d)
        assert len(accepted) in (0, d)
        yield n, accepted

def check(max_d=48, depth=16):
    checked = 0
    for d in range(2, max_d+1):
        for n, words in accepted_groups(d, depth):
            for x,y in product((0,1),repeat=2):
                seen = set()
                for a in words:
                    trace = {}
                    def ask_a(j,u):
                        assert 0 <= j < n and j not in trace
                        trace[j] = u
                        return a[j]
                    na,A = alice(d,x,ask_a)
                    assert na == n and set(trace) == set(range(n))
                    b=tuple(a[j] ^ (trace[j]&y) for j in range(n))
                    assert b in words
                    queried=[]
                    def ask_b(j,v):
                        assert j == len(queried) and v == y
                        queried.append(j)
                        return b[j]
                    nb,B=bob(d,y,ask_b)
                    assert nb == n and (B-A) % d == x*y
                    assert A not in seen
                    seen.add(A)
                    checked += 1
                assert len(seen) == len(words)
    print(f"Exact finite explanatory replay: {checked} terminal/input pairs PASS")

def expected_cost(d):
    """Exact rational value via eventual periodicity of modular remainders."""
    assert d>=1
    seen={}
    r,n,s=1%d,0,Fraction(0)
    while r not in seen:
        seen[r]=(n,s)
        s+=Fraction(r,2**n)
        r=(2*r)%d; n+=1
    k,p=seen[r]
    return p+(s-p)/(1-Fraction(1,2**(n-k)))

if __name__ == "__main__":
    check()
    print("Examples:", {d:str(expected_cost(d)) for d in (2,3,4,5,7,8,9,16)})
