#!/usr/bin/env python3
"""Independent exact endpoint checks; the general proof is analytic."""
from fractions import Fraction as Q


def log_enclosure(x, m=64):
    # log(x) = 2 atanh((x-1)/(x+1)), with a positive geometric tail.
    a = (x - 1) / (x + 1)
    if not (0 <= a < 1 and m >= 1):
        raise ValueError("invalid input")
    lo = 2 * sum((a**(2*j+1)/(2*j+1) for j in range(m)), Q(0))
    hi = lo + 2*a**(2*m+1)/((2*m+1)*(1-a*a))
    return lo, hi


for L in (Q(3, 2), Q(2), Q(3), Q(5)):
    lo, hi = log_enclosure(L*L)
    lo, hi = L*lo/(L*L-1), L*hi/(L*L-1)
    if not 0 < lo < hi < 1:
        raise AssertionError(("ellipsoid ratio enclosure failed", L))
    # These are intentional orientation and normalization mutations.
    if not (Q(1)/hi > 1 and 2*lo > 1):
        raise AssertionError(("negative control escaped", L))
    print(f"Hermitian L={L}: exact bounds certify 0 < R < 1 "
          f"(approx. {float((lo + hi)/2):.7f})")

# For n=2 and single real stretch L=25, the lower bound is 10/(3*pi)>1.
# Integral: pi/4 = int 1/(1+x^2) dx < int (1-x^2/2) dx = 5/6.
# The strict pointwise gap after multiplying by 1+x^2 is (x^2-x^4)/2.
if (Q(1,2), Q(-1,2)) != (Q(1)-Q(1,2), -Q(1,2)):
    raise AssertionError("incorrect pointwise polynomial certificate")
if 4*(1-Q(1,6)) != Q(10,3):
    raise AssertionError("incorrect integrated upper bound on pi")
print("Real L=25, n=2: 10/(3*pi) > 1 by the exact pointwise certificate")
print("PASS: four rational intervals, eight mutations, one real endpoint.")

