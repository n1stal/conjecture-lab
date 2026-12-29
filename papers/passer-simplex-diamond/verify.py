#!/usr/bin/env python3
"""Exact finite consistency checks, not a proof of the analytic theorems."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product


def phase_counts(p, a, b):
    # Squared raw overlap: sum_{x,y} zeta^(a*(x*x-y*y)+b*(x-y)).
    c = Counter((a * (x*x - y*y) + b * (x-y)) % p
                for x in range(p) for y in range(p))
    return [c[t] - c[p-1] for t in range(p-1)]  # reduce modulo Phi_p


mub_cases = 0
for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
    for a, b in product(range(p), repeat=2):
        expected = p if a else (0 if b else p*p)
        assert phase_counts(p, a, b) == [expected] + [0]*(p-2)
        mub_cases += 1
assert phase_counts(7, 0, 0) != [7] + [0]*5  # duplicate-basis negative
assert Q(1,7) < Q(2,5)**2
assert Q(7,5)**2 < 2


def gamma(j, x):
    # On a basis string x, flip bit j and multiply by the parity of lower bits.
    return x ^ (1 << j), (-1)**((x & ((1 << j) - 1)).bit_count())


relations = 0
bell = 0
for k in range(1, 8):
    for x, j in product(range(1 << k), range(k)):
        y, t = gamma(j, x)
        xx, u = gamma(j, y)
        assert (xx, t*u) == (x, 1)
        bell += 1
        for ell in range(j):
            z, v = gamma(ell, x)
            a, b = gamma(j, z)
            c, d = gamma(ell, y)
            assert a == c and v*b == -t*d
            relations += 1
bad_y, bad_s = gamma(0, 0)
assert gamma(0, bad_y) == (0, bad_s)  # replacing the second generator by the first
assert 1 != -bad_s**2                # destroys anticommutation

sign_cases = 0
for t in ((Q(1),), (Q(3,5), Q(-4,5)), (Q(1,7), Q(2,7), Q(3,7)),
          (Q(1,2), Q(1,2), Q(1,2), Q(1,2))):
    k = len(t)
    signs = list(product((-1, 1), repeat=k))
    assert sum(z*z for z in t) <= 1
    for j in range(k):
        assert sum(e[j] for e in signs) == 0
        for i in range(k):
            assert sum(e[j]*e[i]*t[i] for e in signs)/len(signs) == (t[i] if j == i else 0)
            sign_cases += 1
assert sum(z*z for z in (Q(1), Q(1))) > 1   # exceeds the sign-POVM contract
print(f"PASS: {mub_cases} cyclotomic overlaps; p=7 strict witness; "
      f"{relations} anticommuting relations; {bell} signed-permutation/Bell identities; "
      f"{sign_cases} sign-moment identities; duplicate-basis, duplicate-generator "
      "and outside-ball negatives.")
