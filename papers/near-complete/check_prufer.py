"""Finite exact controls; not a proof of the asymptotic theorem."""
from itertools import combinations, product
from heapq import heapify, heappop, heappush


def counts(n, missing):
    """Enumerate every tree of every possible support by its Prüfer code."""
    out = [n] + [0] * (n - 1)
    for k in range(2, n + 1):
        for support in combinations(range(n), k):
            for word in product(range(k), repeat=k - 2):
                degree = [1] * k
                for x in word:
                    degree[x] += 1
                leaves = [v for v in range(k) if degree[v] == 1]
                heapify(leaves)
                for x in word:
                    v = heappop(leaves)
                    if tuple(sorted((support[v], support[x]))) in missing:
                        break
                    degree[x] -= 1
                    if degree[x] == 1:
                        heappush(leaves, x)
                else:
                    v, w = leaves
                    if tuple(sorted((support[v], support[w]))) not in missing:
                        out[k - 1] += 1
    return tuple(out)


def check_pair(lo, hi):
    gaps = [(b * sum(lo) - a * sum(hi)) for a, b in zip(lo, hi)]
    assert all(x < 0 for x in gaps[:-1]) and gaps[-1] > 0
    return gaps


if __name__ == "__main__":
    star = {(0, 1), (0, 2), (0, 3)}
    triangle = {(0, 1), (0, 2), (1, 2)}
    matching = {(0, 1), (2, 3), (4, 5)}
    a, b, c = [counts(8, h) for h in (star, triangle, matching)]
    print("K8 counts (star, triangle, matching):", a, b, c)
    print("K8 star -> triangle cross differences:", check_pair(a, b))
    print("K8 triangle -> matching cross differences:", check_pair(b, c))
    a, b = counts(4, {(0, 1), (0, 2)}), counts(4, {(0, 1), (2, 3)})
    assert a == (4, 4, 5, 3) and b == (4, 4, 4, 4)
    assert a[0]*sum(b) == b[0]*sum(a) and a[1]*sum(b) == b[1]*sum(a)
    print("K4 negative control (strictness fails):", a, b)
