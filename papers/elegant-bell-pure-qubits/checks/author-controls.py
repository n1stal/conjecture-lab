#!/usr/bin/env python3
"""Exact algebra and finite rational controls for SharpElegantBell.tex.

This checker is supplementary, not a proof by tests. Uses SymPy for
symbolic identities and Fraction/integer squares for sign comparisons.
"""

from fractions import Fraction as F
import itertools, json, math, random

if not __debug__:
    raise SystemExit("Assertions must be enabled")
import sympy as sp

counts = {}


def tick(key, n=1):
    counts[key] = counts.get(key, 0) + n


def eq(a, b, name):
    assert sp.factor(a - b) == 0, (name, a, b)
    tick("symbolic_identities")


A, B, t, x, p, u, d, ta = sp.symbols("A B t x p u d ta", positive=True)
E = sp.Matrix([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]])
P = A + (t * t - A * A) / (2 * A) - (t * t - A * A) ** 2 / (2 * A * (A + B) ** 2)
eq(P - t, (t - A) ** 2 * (B - t) * (B + t + 2 * A) / (2 * A * (A + B) ** 2), "majorant")
assert E.T * E == 4 * sp.eye(3)
cols = sp.Matrix(
    [[E[j, i] * E[j, k] for i, k in ((0, 1), (0, 2), (1, 2))] for j in range(4)]
)
assert cols.T * cols == 4 * sp.eye(3) and sp.ones(1, 4) * cols == sp.zeros(1, 3)
tick("symbolic_identities", 2)
tau = 3 * x + (1 - x) * p
ps = 3 * x / (5 * x - 2)
p0 = 3 / (4 * x - 1)
um = 2 * p * p / 3
Rbound = ((1 - x) * u + x * p * (p - 1)) ** 2 / (2 * u)
eq(Rbound.subs(u, um), ((2 + x) * p - 3 * x) ** 2 / 12, "high bound")
eq(
    sp.diff(Rbound, u),
    ((1 - x) ** 2 * u * u - x * x * p * p * (p - 1) ** 2) / (2 * u * u),
    "high derivative",
)
eq(5 * x - 2 - x * (4 * x - 1), 2 * (1 - x) * (2 * x - 1), "pstar<=p0")
eq(tau + ((2 + x) * p - 3 * x), 3 * p, "high long radicand")
eq(tau - ((2 + x) * p - 3 * x) / 3, 4 * x + (1 - 4 * x) * p / 3, "high short radicand")
eq(
    144 * x * x / (4 * x - 1) - 16 * (1 + 2 * x),
    16 * (1 - x) ** 2 / (4 * x - 1),
    "Hu deficit",
)
Dsq = sp.Rational(8, 3) * x * (1 - x) * p * (p - 1)
ds = 4 * x * (1 - x) / (5 * x - 2)
eq(Dsq.subs(p, ps), ds**2, "low endpoint square")
eq((sp.diff(Dsq, p) / 2).subs(p, ps), ds * (2 + x) / 3, "low endpoint derivative")
eq(ds, ((2 + x) * ps - 3 * x) / 3, "matching branches")
eq(tau.subs(p, ps), 3 * x * (4 * x - 1) / (5 * x - 2), "tau at pstar")
eq(
    (2 * Dsq * tau.diff(p) - Dsq.diff(p) * tau),
    -(sp.Rational(8, 3) * x * (1 - x)) * (3 * x * (2 * p - 1) + (1 - x) * p),
    "ratio monotonic",
)
eq(
    2 * Dsq * Dsq.diff(p, 2) - Dsq.diff(p) ** 2,
    -((sp.Rational(8, 3) * x * (1 - x)) ** 2),
    "d concavity numerator",
)
eq((ta + 3 * d) * (ta - d) - ta**2, d * (2 * ta - 3 * d), "geometric mean")
eq((1 + 2 * x) * 2 - 4 * x, 2, "L(1)")
eq(4 * x + (1 - 4 * x) * p0 / 3, 4 * x - 1, "h(p0) short square")
eq(
    144 * x * x / (4 * x - 1) - 36,
    36 * (2 * x - 1) ** 2 / (4 * x - 1),
    "violation transition",
)


def sign(a):
    return (a > 0) - (a < 0)


def radical_sign(a, b, q):
    """Sign of a+b sqrt(q) using only rational arithmetic."""
    assert q >= 0
    if not b or not q:
        return sign(a)
    if not a:
        return sign(b)
    if sign(a) == sign(b):
        return sign(a)
    return sign(a) * sign(a * a - b * b * q)


def check_high(x, p, *, optimum=False):
    m = F(144) * x * x / (4 * x - 1)
    a = 3 * p
    b = 4 * x + (1 - 4 * x) * p / 3
    assert a >= 0 and b >= 0
    # h(p)^2 = a+9b+6sqrt(ab).
    gap_sign = radical_sign(m - a - 9 * b, -F(6), a * b)
    assert gap_sign >= 0
    if optimum:
        assert gap_sign == 0
    tick("exact_high_grid")


def check_low(x, p):
    m = F(144) * x * x / (4 * x - 1)
    tau = 3 * x + (1 - x) * p
    q = F(8, 3) * x * (1 - x) * p * (p - 1)  # d^2
    assert 4 * tau * tau / 9 >= q
    # f^2=10*tau-6d+6sqrt(tau^2+2*tau*d-3q);
    # first compare the nonnegative right side after isolating sqrt.
    k = m - 10 * tau
    assert radical_sign(k, F(6), q) >= 0
    assert radical_sign(k * k + 144 * q - 36 * tau * tau, 12 * k - 72 * tau, q) >= 0
    # L=tau+2d+sqrt((tau+3d)(tau-d))-4*x*(2*p-1).
    # If k0 = 4*x*(2*p-1)-tau-2d > 0, compare squares exactly.
    k0 = 4 * x * (2 * p - 1) - tau
    if radical_sign(k0, -F(2), q) > 0:
        assert radical_sign(tau * tau - 7 * q - k0 * k0, 2 * tau + 4 * k0, q) >= 0
    tick("exact_low_grid")


for den in (16, 31, 64, 127):
    for num in range((den + 1) // 2, den):
        xx = F(num, den)
        star = 3 * xx / (5 * xx - 2)
        opt = 3 / (4 * xx - 1)
        assert 1 < star <= opt <= 3
        assert F(4) * xx * (1 - xx) / (5 * xx - 2) <= F(2, 3) * (
            3 * xx * (4 * xx - 1) / (5 * xx - 2)
        )
        for i in range(33):
            check_low(xx, 1 + (star - 1) * F(i, 32))
            check_high(xx, star + (3 - star) * F(i, 32))
        check_high(xx, opt, optimum=True)
        tick("exact_attainment")
# endpoints and explicit exact contradiction
assert F(144) * F(1, 2) ** 2 / (4 * F(1, 2) - 1) == 36
assert F(144) * F(1) ** 2 / (4 * F(1) - 1) == 48
C = F(3, 4)
xx = C * C
score2 = F(144) * xx * xx / (4 * xx - 1)
assert score2 == F(729, 20) > 36 > 16 * (1 + 2 * xx) == 34
tick("explicit_counterexample")
# The prior cold audit's all-rational real-plane witness.
a = [(F(0), F(1)), (F(7, 25), F(24, 25)), (-F(7, 25), F(24, 25))]
b = [
    (F(0), F(1)),
    (F(40, 401), -F(399, 401)),
    (F(5, 13), -F(12, 13)),
    (-F(5, 13), -F(12, 13)),
]
assert all(sum(z * z for z in v) == 1 for v in a + b)
values = [
    sum(int(E[j, i]) * (C * a[i][0] * b[j][0] + a[i][1] * b[j][1]) for i in range(3))
    for j in range(4)
]
assert values == [F(73, 25), F(9177, 10025), F(141, 130), F(141, 130)]
assert sum(values) == 6 + F(121, 26065)
tick("explicit_counterexample")
# Bell-diagonal mixture retains T, exactly in rational matrix arithmetic.
X = sp.Matrix([[0, 1], [1, 0]])
Y = sp.Matrix([[0, -sp.I], [sp.I, 0]])
Z = sp.diag(1, -1)
cp, cm = sp.Matrix([1, 0, 0, 1]), sp.Matrix([1, 0, 0, -1])
rho = (1 + sp.Rational(3, 4)) * cp * cp.T / 4 + (1 - sp.Rational(3, 4)) * cm * cm.T / 4
assert sp.trace(rho) == 1
mat = sp.Matrix(
    3, 3, lambda i, j: sp.trace(rho * sp.kronecker_product((X, Y, Z)[i], (X, Y, Z)[j]))
)
assert mat == sp.diag(sp.Rational(3, 4), -sp.Rational(3, 4), 1)
tick("explicit_counterexample")


# Independent exact rational strategies. The square-root interval comparisons
# use integer isqrt only; no floats and no near-equality rounding tolerance.
def dot(a, b):
    return sum(i * j for i, j in zip(a, b))


def point(m, n, D):
    den = D * D + m * m + n * n
    v = F(2 * m * D, den), F(2 * n * D, den), F(D * D - m * m - n * n, den)
    assert dot(v, v) == 1
    return v


def root_bounds(q, M=10**14):
    assert q >= 0
    lo = math.isqrt(q.numerator * M * M // q.denominator)
    assert F(lo * lo, M * M) <= q < F((lo + 1) ** 2, M * M)
    return F(lo, M), F(lo + 1, M)


rng = random.Random(30122026)
for _ in range(3000):
    xx = F(rng.randrange(1, 100), 100)
    aa = [
        point(rng.randrange(-40, 41), rng.randrange(-40, 41), rng.randrange(1, 41))
        for __ in range(3)
    ]
    v = [
        tuple(sum(int(E[j, i]) * aa[i][k] for i in range(3)) for k in range(3))
        for j in range(4)
    ]
    w = [xx * (z[0] ** 2 + z[1] ** 2) + z[2] ** 2 for z in v]
    if all(abs(a[2]) == 1 for a in aa):
        continue
    M = 36 if xx <= F(1, 2) else 144 * xx * xx / (4 * xx - 1)
    hi = sum(root_bounds(q)[1] for q in w)
    assert hi * hi <= M
    tick("rational_strategy_interval_certificates")
print(
    json.dumps(
        {
            "result": "PASS",
            "checks": counts,
            "proof_status": "symbolic identities plus finite exact tests, not a standalone proof",
        },
        sort_keys=True,
        indent=2,
    )
)
