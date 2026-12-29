#!/usr/bin/env python3
"""Exact finite checks for the circle and two quadratic controls.

Not a proof of the general inequality. Verifies numerical constants using
independent angle-derived closed forms and rational enclosures for the
two-index expansion. No third-party dependencies.
"""
from fractions import Fraction as Q
from math import comb


def enclosure(a, terms):
    """Bounds n/(2*pi^2) via log(1+a(z+w)), grouped by total degree."""
    r = a * a
    finite = Q(1)
    for k in range(2, terms + 2):
        weighted_binomial = sum(m*(k-m)*comb(k, m)**2
                                for m in range(1, k))
        vandermonde = k*(k-1)*comb(2*k-2, k-1)
        if weighted_binomial != vandermonde:
            raise AssertionError(f'coefficient mismatch, k={k}')
        finite += 2*r**k*Q(weighted_binomial, k*k)
    # j=k-1. Bound j/(j+1)*binom(2j,j) by 4**j.
    return finite, finite + 2*r*(4*r)**(terms+1)/(1-4*r)


def verify(a, positive_sqrt, expected, terms=24):
    if not (0 <= a < Q(1,2) and positive_sqrt > 0):
        raise AssertionError('outside the admitted parameter range')
    if positive_sqrt**2 != 1-4*a*a:
        raise AssertionError('incorrect rational square root')
    boundary_result = (1-2*a*a)/positive_sqrt
    if boundary_result != expected:
        raise AssertionError('incorrect direct-angle value')
    low, high = enclosure(a, terms)
    if a == 0:
        if low != expected or high != expected:
            raise AssertionError('circle normalization')
    else:
        if not low < expected < high:
            raise AssertionError('two independent values disagree')
        for bad in (2-expected, 1+(expected-1)/2, 1+2*(expected-1)):
            if low <= bad <= high:
                raise AssertionError('failed sign/factor negative control')
    print(f'a={a}: ratio {expected}; '
          f'coefficient tail span < {float(high-low):.3g}' if a else
          'a=0: circle ratio exactly 1')


verify(Q(0), Q(1), Q(1))
verify(Q(3,10), Q(4,5), Q(41,40))
verify(Q(5,26), Q(12,13), Q(313,312))
print('PASS: 72 finite Vandermonde identities; 6 sign/factor mutations rejected.')

