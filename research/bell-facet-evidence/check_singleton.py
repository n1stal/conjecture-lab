#!/usr/bin/env python3
"""Exact certificate of a two-root-Hessian limitation, NOT a Gill counterexample.

The Bell functional has full event coverage, full marginal rank, a singleton
tight matching and PSD pair Hessians at every partial-entanglement parameter,
but a rational quantum violation. It is not facet-defining.
Only Python's standard library is used.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod

M = 6
SIGNS = list(product((-1, 1), repeat=M))
COLS = [g for g in SIGNS if prod(g) == 1]
N = len(COLS)
BIAS = Q(18, 5)
K = Q(120)
dot = lambda x, y: sum(a * b for a, b in zip(x, y))
field = {a: [BIAS + dot(g, a) for g in COLS] for a in SIGNS}
response = {a: tuple(1 if x > 0 else -1 for x in field[a]) for a in SIGNS}
assert all(x != 0 for a in SIGNS for x in field[a])
assert all(sum(abs(x) for x in field[a]) == K for a in SIGNS)
assert len(set(response.values())) == len(SIGNS) == 64
assert all(
    {(a[i], response[a][j]) for a in SIGNS} == set(product((-1, 1), repeat=2))
    for i in range(M) for j in range(N)
)

def rank(rows):
    rows = [list(map(Q, row)) for row in rows]
    r = 0
    for j in range(len(rows[0])):
        p = next((i for i in range(r, len(rows)) if rows[i][j]), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        a = rows[r][j]
        rows[r] = [x / a for x in rows[r]]
        for i in range(r + 1, len(rows)):
            c = rows[i][j]
            if c:
                rows[i] = [x - c * y for x, y in zip(rows[i], rows[r])]
        r += 1
    return r

assert rank([(1, *a, *response[a]) for a in SIGNS]) == M + N + 1 == 39
assert len(SIGNS) < (M + 1) * (N + 1) - 1  # not a facet

# For each of the 2016 pairs, two-root physical Hessian:
# Alice diag (p D_a+q D_b) I; Bob diag (p f_j+q e_j);
# off-diagonal -2sqrt(pq) c_j. Eliminate positive Bob diagonal.
# By the verified column/loss symmetries, its Schur complement
# is a scalar on span(1) and on its orthogonal complement.
# Exact constraints below prove both scalars nonnegative for ALL p,q>=0.
def alice_loss(a, b):
    vals = [a[i] * sum(g[i] * bj for g, bj in zip(COLS, b)) for i in range(M)]
    assert len(set(vals)) == 1 and vals[0] > 0
    return Q(vals[0])

types = Counter()
for a, a2 in combinations(SIGNS, 2):
    b, b2 = response[a], response[a2]
    I = [i for i in range(M) if a[i] != a2[i]]
    J = [j for j in range(N) if b[j] != b2[j]]
    d = len(I)
    D1, D2 = alice_loss(a, b), alice_loss(a2, b2)
    profiles = [Counter() for _ in I]
    fs, es = [], []
    for j in J:
        c = [a[i] * b[j] * COLS[j][i] for i in I]
        f, e = abs(field[a][j]), abs(field[a2][j])
        fs.append(f)
        es.append(e)
        assert f > 0 and e > 0
        assert f + e == 2 * sum(c)
        if d == 1:
            continue
        negs = [i for i, x in enumerate(c) if x < 0]
        assert len(negs) <= 1
        if negs:
            profiles[negs[0]][(f, e)] += 1

    # 1^T S 1=sum_j f_j e_j (p-q)^2/(p f_j+q e_j)>=0
    # from the following exact identities.
    assert d * D1 == sum(es) and d * D2 == sum(fs)
    if d == 1:
        types["distance one"] += 1
        continue
    assert all(x == profiles[0] for x in profiles)
    # all-positive columns have no effect on 1-perp;
    # each negative-position profile contributes
    # 16 p q sum_{(f,e) in profile} (p f+q e)^(-1).
    P = list(profiles[0].elements())
    if not P:
        types["all positive"] += 1
    elif len(P) == 1:
        # p/q=t>0; positivity iff a t^2+b t+c>=0.
        f, e = P[0]
        aa, bb, cc = D1 * f, D1 * e + D2 * f - 16, D2 * e
        assert aa > 0 and cc > 0
        assert bb >= 0 or 4 * aa * cc > bb * bb
        types["one-negative, single profile"] += 1
    elif len(P) == 2:
        # swap symmetry gives
        # 4pq[(pf+qe)^(-1)+(pe+qf)^(-1)] <= 2/E.
        assert P[0] == P[1][::-1] and D1 == D2
        E = sum(P[0]) / 2
        assert E > 0 and D1 >= 8 / E
        types["one-negative, swapped profiles"] += 1
    else:
        raise AssertionError(P)
assert sum(types.values()) == 2016

# Explicit maximally entangled qubit strategy. Real matrices I,X,Z.
# tr(A B)/2 is the Euclidean dot product of coefficients in orthogonal basis
# I,Z,X, whose normalized Hilbert-Schmidt inner product is identity.
# Tuple (i,z,x) is a reflection if i=+-1,z=x=0 or i=0,z^2+x^2=1.
A = [(0,1,0), (-1,0,0), (0,0,1), (0,0,1), (0,-1,0), (1,0,0)]
B = []
exceptional = 0
for g in COLS:
    if g[1] == 1 and g[5] == -1 and g[0] == -g[4] and g[2] == g[3]:
        B.append((0, Q(20,29)*g[0], Q(21,29)*g[2]))
        exceptional += 1
    else:
        B.append((1,0,0))
assert exceptional == 4
assert all((abs(i) == 1 and not z and not x) or
           (not i and z*z+x*x == 1) for i,z,x in A+B)
value = sum(BIAS * Bg[0] + sum(g_i * dot(Ai,Bg) for g_i,Ai in zip(g,A))
            for g,Bg in zip(COLS,B))
assert value - K == Q(16,145) > 0

print("Tight matching:", len(SIGNS), "roots; all joint events occur; marginal rank:", M+N+1)
print("Every partial-entanglement pair Hessian PSD (exact rational conditions):", dict(types))
print("Actual rational qubit gain:", value - K, "; not a facet:", len(SIGNS), "<", (M+1)*(N+1)-1)
