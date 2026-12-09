#!/usr/bin/env python3
"""Exact finite arithmetic certificate, NOT a graph enumeration.

Given the mathematical reduction in the accompanying proof, this proves
there are no 8 pairwise strongly cospectral vertices in any cubelike graph
of dimension 7. Python standard library, integer arithmetic only.
"""

from itertools import combinations_with_replacement

D = 7
TOTAL = 1 << D
FIBER = 16
LIMIT = (TOTAL - 1) // 2       # 63 after complement
INF = 10**30


def parity(x):
    return x.bit_count() & 1


def mean_patterns():
    """All Walsh transforms of 128 subsets of F_2^3 minus zero.
    Coordinate 1 is the fixed nonzero sigma. Sort fibers only within
    each residue class; keep a=0 explicitly distinguished for removed PF.
    """
    out = set()
    for mask in range(1 << 7):
        mu = tuple(sum(1 - 2 * parity(a & x)
                       for x in range(1, 8) if mask & (1 << (x - 1)))
                   for a in range(8))
        g0 = (mu[0],) + tuple(sorted(mu[a] for a in (2, 4, 6)))
        g1 = tuple(sorted(mu[a] for a in (1, 3, 5, 7)))
        out.add((g0, g1))
    return sorted(out)


def lattice(residue):
    # Relaxation: every graph eigenvalue lies in [-63,63]. We need not
    # exclude the removed degree eigenvalue n from these options.
    return tuple(x for x in range(-LIMIT, LIMIT + 1)
                 if x % 4 == residue % 4)


def multiplicity_floor(vals, count):
    """Minimal sum of squares for count integers in vals when each has
    multiplicity at most 16. Greedy smallest squared magnitudes."""
    squares = sorted(x * x for x in vals)
    full, rem = divmod(count, FIBER)
    if full + (rem != 0) > len(squares):
        return INF
    return FIBER * sum(squares[:full]) + (
        rem * squares[full] if rem else 0)


def endpoint_options(vals, N, S, limit):
    """All endpoint choices l <= S/N <= u with chord second-moment lower
    bound <= limit. The bitmask is just the set of USED PHYSICAL VALUES.
    No real numbers or approximations occur.
    """
    out = []
    for i, j in combinations_with_replacement(range(len(vals)), 2):
        l, u = vals[i], vals[j]
        if N * l <= S <= N * u:
            cost = S * (l + u) - N * l * u
            assert cost >= 0
            if cost <= limit:
                out.append((cost, (1 << i) | (1 << j)))
    return sorted(out)


def min_group(vals, specs, limit):
    """Exact minimum total chord cost among pairwise disjoint endpoint
    sets, truncated at limit (None when no solution <= limit).
    specs contains four (number_of_entries, sum_of_entries) pairs.
    """
    if limit < 0:
        return None
    options = [endpoint_options(vals, N, S, limit) for N, S in specs]
    if any(not a for a in options):
        return None
    options.sort(key=len)
    suffix = [0] * (len(options) + 1)
    for i in range(len(options) - 1, -1, -1):
        suffix[i] = suffix[i + 1] + options[i][0][0]
    best = limit + 1

    def dfs(i, used, energy):
        nonlocal best
        if energy + suffix[i] >= best:
            return
        if i == len(options):
            best = energy
            return
        for cost, mask in options[i]:
            if energy + cost + suffix[i + 1] >= best:
                # Remaining choices are sorted by cost.
                break
            if not used & mask:
                dfs(i + 1, used | mask, energy + cost)

    dfs(0, 0, 0)
    return best if best <= limit else None


def verify():
    patterns = mean_patterns()
    assert len(patterns) == 22

    # sigma=0: all 127 remaining eigenvalues lie in a single residue
    # class. The fiber partition bounds each multiplicity by 16.
    zero_floors = tuple(multiplicity_floor(lattice(r), TOTAL - 1)
                        for r in range(4))
    assert min(zero_floors) > TOTAL * TOTAL // 4

    tested = crude_excluded = first_excluded = second_excluded = 0
    for n in range(1, LIMIT + 1):
        budget = TOTAL * n - n * n
        v0, v1 = lattice(n), lattice(n - 2)
        lo0 = multiplicity_floor(v0, 4 * FIBER - 1)
        lo1 = multiplicity_floor(v1, 4 * FIBER)
        for group0, group1 in patterns:
            tested += 1
            if lo0 + lo1 > budget or group0[0] > n:
                crude_excluded += 1
                continue

            # Remove one copy of the known degree eigenvalue n from
            # fiber a=0. Every other fiber still has 16 characters.
            spec0 = [(FIBER - 1, FIBER * group0[0] - n)]
            spec0 += [(FIBER, FIBER * mu) for mu in group0[1:]]
            spec1 = [(FIBER, FIBER * mu) for mu in group1]

            e0 = min_group(v0, spec0, budget - lo1)
            if e0 is None:
                first_excluded += 1
                continue
            e1 = min_group(v1, spec1, budget - e0)
            if e1 is None:
                second_excluded += 1
                continue
            raise AssertionError(
                ("FEASIBLE necessary moments", n, group0, group1,
                 e0, e1, budget))

    assert tested == 63 * 22
    assert tested == crude_excluded + first_excluded + second_excluded
    print("sigma=0 lower floors:", zero_floors)
    print("nonzero sigma canonical cases:", tested)
    print("excluded by crude floor/degree:", crude_excluded)
    print("excluded by residue-0 endpoint minimum:", first_excluded)
    print("excluded by residue-1 endpoint minimum:", second_excluded)
    print("PASS: no feasible eight-fiber spectral moments in dimension 7")


if __name__ == "__main__":
    verify()
