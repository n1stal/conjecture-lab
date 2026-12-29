#!/usr/bin/env python3
"""Exact finite checks for the tetrahedron-mirror note. Not a proof verifier."""
from fractions import Fraction
from itertools import combinations, permutations
from math import prod


def det(rows):
    n = len(rows)
    return sum(
        (-1) ** sum(p[i] > p[j] for i, j in combinations(range(n), 2))
        * prod(rows[i][p[i]] for i in range(n))
        for p in permutations(range(n))
    )


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def fixture(vertices):
    vector = lambda i, j: sub(vertices[j], vertices[i])
    lengths = [dot(vector(i, j), vector(i, j))
               for i, j in combinations(range(4), 2)]
    cosines = []
    for i in range(4):
        for j, k in combinations([j for j in range(4) if j != i], 2):
            u, v = vector(i, j), vector(i, k)
            cosines.append(Fraction(dot(u, v)**2, dot(u, u)*dot(v, v)))
    volume6 = det([vector(0, i) for i in range(1, 4)])
    return lengths, cosines, volume6


def orbit_det(horizontal, k, v):
    return det([[a[0] for a in horizontal], [a[1] for a in horizontal],
                v, [k_i * v_i for k_i, v_i in zip(k, v)]])


def eq_coefficient(horizontal, k, i, j):
    l, m = [x for x in range(4) if x not in (i, j)]
    cross = det([horizontal[l], horizontal[m]])
    return (-1)**(5+i+j) * cross * (k[j]-k[i])


V = [(0, 0, 0), (3, 1, 1), (1, 5, 2), (2, 1, 6)]
lengths, cosines, d = fixture(V)
assert lengths == [11, 30, 41, 21, 26, 33] and len(set(lengths)) == 6
assert cosines == [Fraction(x) for x in [
    "10/33", "169/451", "361/1230", "1/231", "2/143", "7/78",
    "40/63", "11/90", "28/99", "392/533", "44/123", "361/858",
]]
assert len(set(cosines)) == 12 and d != 0
print("PASS: nondegenerate integer fixture, six distinct squared lengths,")
print("      twelve distinct squared cosines; determinant", d)

lengths, cosines, d = fixture([(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)])
assert d and len(set(lengths)) < 6 and len(set(cosines)) < 12
print("PASS: symmetric fixture rejected by both distinctness tests")

samples = [
    ([(2, 1), (-2, -1), (1, 3), (-1, -3)], (0, 0, 1, 1)),
    ([(1, 0), (-1, 0), (1, 1), (1, -1)], (0, 0, 2, 3)),
    ([(1, 0), (0, 1), (1, 1), (-3, 1)], (0, 1, -2, 5)),
]
for horizontal, k in samples:
    coefficients = {}
    for i, j in combinations(range(4), 2):
        v = [int(x in (i, j)) for x in range(4)]
        coefficients[i, j] = eq_coefficient(horizontal, k, i, j)
        assert orbit_det(horizontal, k, v) == coefficients[i, j]
    assert any(coefficients.values())
    for v in [(1, 1, 1, 1), (3, -5, 14, 2), (0, 1, 0, 2), (-2, 123, 0, 0)]:
        assert orbit_det(horizontal, k, v) == sum(
            c * v[i] * v[j] for (i, j), c in coefficients.items())
    assert orbit_det(horizontal, (4, 4, 4, 4), (3, -5, 14, 2)) == 0
print("PASS: signed screw determinant coefficients, 30 exact checks;")
print("      constant-k negative control is identically zero by row dependence")
print("Scope: finite algebraic receipts only; the general proof is in the note.")


A, B, C, D, M = (-1, 0, 0), (2, 0, 0), (0, 1, 0), (0, 0, 2), (0, 0, 0)
T = [A, B, C, D]
f = lambda p: (-p[1], -p[0], p[2])
g = lambda p: (p[2], p[1], p[0])
assert f(A) == C and f(C) == A and f(M) == M and f(D) == D
assert g(B) == D and g(D) == B and g(M) == M and g(C) == C
assert M == tuple((2*a + b)//3 for a, b in zip(A, B))
assert all(2*a + b == 3*m for a, b, m in zip(A, B, M))
d2 = lambda p, q: dot(sub(p, q), sub(p, q))
allowed = [p for p in permutations(range(4)) if all(
    d2(T[i], T[j]) == d2(T[p[i]], T[p[j]])
    for i, j in combinations(range(4), 2))]
assert allowed == [(0, 1, 2, 3)]
assert all(det([h((1, 0, 0)), h((0, 1, 0)), h((0, 0, 1))]) == -1
           for h in (f, g))
print("PASS: genuine two-piece exception; both pieces reflection-invariant,")
print("      but the whole tetrahedron admits only the identity isometry.")

