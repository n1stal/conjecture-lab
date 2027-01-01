#!/usr/bin/env python3
"""Exact finite diagnostic for the seven-vertex cycle--Ore counterexample.

No dependencies beyond Python's standard library. The main counterexample
is proved without enumeration in the manuscript. The exhaustive small-order
check is additional computational evidence for order minimality.
"""
from functools import lru_cache
from itertools import combinations, permutations
from collections import Counter

if not __debug__:
    raise RuntimeError("Assertions required")

N = 7
A, B, C, D, X, Y, Z = range(N)
EDGES = ((A, X), (A, Y), (A, Z), (B, X), (B, Y), (B, Z),
         (X, C), (C, D), (Y, Z))


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def mask_of(vertices):
    return sum(1 << v for v in vertices)


def adjacency(n, edges):
    adj = [0] * n
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v
        assert not (adj[u] >> v & 1)
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return tuple(adj)


def violation(adj, residual):
    size = residual.bit_count()
    for u in bits(residual):
        du = (adj[u] & residual).bit_count()
        for v in bits(adj[u] & residual):
            if u < v and du + (adj[v] & residual).bit_count() > size - 2:
                return u, v
    return None


def is_cycle_mask(adj, mask):
    """Does the induced vertex set admit a cycle, including degeneracies?"""
    size = mask.bit_count()
    if size <= 1:
        return True
    if size == 2:
        u, v = tuple(bits(mask))
        return bool(adj[u] >> v & 1)
    if any((adj[u] & mask).bit_count() < 2 for u in bits(mask)):
        return False
    start = next(bits(mask))

    @lru_cache(None)
    def extend(u, left):
        if not left:
            return bool(adj[u] >> start & 1)
        return any(extend(v, left ^ (1 << v)) for v in bits(adj[u] & left))

    return extend(start, mask ^ (1 << start))


def actual_cycles(adj):
    """Independently enumerate each un-oriented genuine cycle once."""
    n = len(adj)
    for size in range(3, n + 1):
        for vertices in combinations(range(n), size):
            start = vertices[0]
            for tail in permutations(vertices[1:]):
                if tail[0] > tail[-1]:
                    continue
                cycle = (start,) + tail
                if all(adj[u] >> v & 1
                       for u, v in zip(cycle, cycle[1:] + cycle[:1])):
                    yield cycle


def verify_witness():
    adj = adjacency(N, EDGES)
    full = (1 << N) - 1
    simple_cycles = tuple(actual_cycles(adj))
    counts = Counter(map(len, simple_cycles))
    assert counts == {3: 2, 4: 3, 5: 2}
    degenerate = {0} | {1 << v for v in range(N)} | {mask_of(e) for e in EDGES}
    genuine = {mask_of(cyc) for cyc in simple_cycles}
    cycle_masks = degenerate | genuine
    assert len(cycle_masks) == 23
    assert cycle_masks == {m for m in range(1 << N) if is_cycle_mask(adj, m)}

    # One row per symmetry orbit: removed cycle set, residual bad edge,
    # degree sum for that edge. Symmetries are A<->B and Y<->Z.
    rows = (
        ((), (Y, Z), 6),
        ((A,), (B, Y), 5),
        ((X,), (Y, Z), 6),
        ((Y,), (A, X), 5),
        ((C,), (Y, Z), 6),
        ((D,), (Y, Z), 6),
        ((A, X), (B, Y), 4),
        ((A, Y), (B, X), 4),
        ((Y, Z), (X, C), 5),
        ((X, C), (Y, Z), 6),
        ((C, D), (Y, Z), 6),
        ((A, Y, Z), (X, C), 4),
        ((A, B, Y, Z), (X, C), 3),
        ((A, B, X, Y), (C, D), 2),
        ((A, B, X, Y, Z), (C, D), 2),
    )
    covered = set()
    gaps = []
    for removed, edge, expected in rows:
        for swap_ab in (False, True):
            for swap_yz in (False, True):
                p = list(range(N))
                if swap_ab:
                    p[A], p[B] = p[B], p[A]
                if swap_yz:
                    p[Y], p[Z] = p[Z], p[Y]
                m = mask_of(p[v] for v in removed)
                r = full ^ m
                u, v = (p[w] for w in edge)
                assert m in cycle_masks
                assert (r >> u & 1) and (r >> v & 1) and (adj[u] >> v & 1)
                degree_sum = (adj[u] & r).bit_count() + (adj[v] & r).bit_count()
                assert degree_sum == expected
                gap = degree_sum - (r.bit_count() - 2)
                assert gap > 0
                covered.add(m)
                gaps.append(gap)
    assert covered == cycle_masks
    assert all(violation(adj, full ^ m) is not None for m in cycle_masks)
    print("Genuine cycles by length:", dict(sorted(counts.items())))
    print("Cycle vertex sets:", len(cycle_masks))
    print("Symmetry representatives:", len(rows))
    print("Minimum displayed violation gap:", min(gaps))


def verify_smaller():
    total = 0
    for n in range(1, N):
        edge_list = tuple(combinations(range(n), 2))
        full = (1 << n) - 1
        count = 0
        for g in range(1 << len(edge_list)):
            adj = adjacency(n, (edge_list[i] for i in bits(g)))
            found = False
            for m in range(1 << n):
                if violation(adj, full ^ m) is None and is_cycle_mask(adj, m):
                    found = True
                    break
            assert found, (n, g)
            count += 1
        assert count == 1 << (n * (n - 1) // 2)
        print(f"Order {n}: {count} labelled graphs passed")
        total += count
    assert total == 33867
    print("Total smaller nonempty labelled graphs:", total)


if __name__ == "__main__":
    verify_witness()
    verify_smaller()
    print("PASS")
