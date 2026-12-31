#!/usr/bin/env python3
"""Independent Hu audit: symbolic identities and adversarial diagnostic controls."""

if not __debug__:
    raise SystemExit("Assertions must be enabled")
import sympy as sp
from itertools import product
from math import sqrt, cos, sin, pi
from random import Random

A, B, s = sp.symbols("A B s", positive=True)
R = sp.expand(-((s - A) ** 2) * (s - B) * (s + 2 * A + B) / (2 * A * (A + B) ** 2))
pol = sp.Poly(R, s)
assert sp.factor(pol.nth(1)) == -1 and pol.nth(3) == 0 and sp.factor(pol.nth(4)) < 0
x, p = sp.symbols("x p", positive=True)
ps = 3 * x / (5 * x - 2)
p0 = 3 / (4 * x - 1)
ts = 3 * x + (1 - x) * ps
ds = 4 * x * (1 - x) / (5 * x - 2)
assert sp.factor(ds**2 - sp.Rational(8, 3) * x * (1 - x) * ps * (ps - 1)) == 0
assert sp.factor((4 * x * (1 - x) * (2 * ps - 1) / 3) / ds - (2 + x) / 3) == 0
assert sp.factor(((2 + x) * ps - 3 * x) / 3 - ds) == 0
assert sp.factor((4 * x - 1) * (5 * x - 2) * (p0 - ps) - 6 * (1 - x) * (2 * x - 1)) == 0
assert (
    sp.factor((12 * x) ** 2 - (4 * x - 1) * 16 * (1 + 2 * x) - 16 * (1 - x) ** 2) == 0
)
assert sp.factor(((2 + x) * p0 - 3 * x) * (4 * x - 1) - 6 * (1 - x) * (2 * x + 1)) == 0
for u in product([-1, 0, 1], repeat=3):
    patt = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
    assert sum(abs(sum(h * v for h, v in zip(row, u))) for row in patt) == max(
        4 * max(map(abs, u)), 2 * sum(map(abs, u))
    )
print(
    "Exact: Hermite factor coefficient, branch value/slope, branch order, Jensen gap, 27 scalar endpoints PASS."
)
# Direct physics diagnostic: complex qubit contractions, optimizing *independently* by exact 2x2 trace norm on Bob.
import numpy as np

I = np.eye(2)
Z = np.diag([1, -1])
X = np.array([[0, 1], [1, 0]])
Y = np.array([[0, -1j], [1j, 0]])
S = np.array(patt)
paulis = np.array([X, Y, Z])
rng = np.random.default_rng(20261230)


def S_Bopt(aa, x):
    rho = np.diag(np.sqrt([(1 + sqrt(1 - x)) / 2, (1 - sqrt(1 - x)) / 2]))
    cond = np.einsum("ji,ikl->jkl", S, aa).transpose(0, 2, 1)
    return np.abs(np.linalg.eigvalsh(rho @ cond @ rho)).sum()


def F(x):
    return 6.0 if x <= 0.5 else 12 * x / sqrt(4 * x - 1)


def obs(a):
    return np.einsum("ij,jkl->ikl", a, paulis)


xs = (
    0.0,
    1.0e-6,
    0.13,
    0.499999999,
    0.5,
    0.500000001,
    0.5625,
    0.625,
    0.87,
    0.999999999,
    1.0,
)
for x in xs:
    t = 1 if x <= 0.5 else 1 / sqrt(4 * x - 1)
    r = sqrt(max(0, 1 - t * t))
    aa = np.array(
        [[r * cos(j * 2 * pi / 3), r * sin(j * 2 * pi / 3), t] for j in range(3)]
    )
    assert abs(S_Bopt(obs(aa), x) - F(x)) < 3.0e-12
    for i in range(1200):
        a = rng.normal(size=(3, 3))
        a /= np.linalg.norm(a, axis=1)[:, None]
        aa = obs(a)
        for k in range(i % 4):
            aa[k] = (1 if rng.random() < 0.5 else -1) * I
        if i % 5 == 4:
            for k in range(3):
                h = rng.uniform(-1, 1)
                t = rng.uniform(0, 1 - abs(h))
                aa[k] = h * I + t * aa[k]
        assert S_Bopt(aa, x) <= F(x) + 2.0e-12
print(
    "Direct Bob trace-norm optimization: 13200 arbitrary/extremal faces, incl deterministic Alice and endpoints; 11 exact-family floating controls PASS."
)
