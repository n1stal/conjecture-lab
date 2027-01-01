"""Finite diagnostics for Making 5-holed graphs chordal by deleting cliques."""

from itertools import combinations, combinations_with_replacement


def build(k):
    """Use the construction table and produce the claimed bags and deletions."""
    adj, cycles, deleted, bags = [], [], [], []

    def add(near):
        v = len(adj)
        adj.append(set(near))
        for w in near:
            adj[w].add(v)
        return v

    for step in range(k):
        old = set(range(len(adj)))
        a = add(set())
        b = add({a})
        c = add({b})
        d = add({c})
        e = add({a, d})
        cycles.append({a, b, c, d, e})
        if step == 0:
            K, T = {a, b}, {d}
            marked = 0
            bags.append((cycles[0].copy(), None))
        else:
            p = add(K | {a, b})
            q = add(old | {c, d, e})
            r = add(T | {a, b, p})
            for bag, _ in bags:
                bag.add(q)
            bags.append((K | T | {p, q, r}, marked))
            K, T = {a, b, p, r}, {d, q}
            marked = len(bags)
            bags.append((K | T, marked - 1))
            bags.append(({b, c, d, q}, marked))
            bags.append(({a, e, d, q}, marked))
        deleted.append(K)
    return adj, cycles, deleted, bags


def holes(adj):
    """Grow induced paths from the smallest vertex, stopping on closure."""
    def extend(path):
        start = path[0]
        if len(path) >= 3 and start in adj[path[-1]]:
            if len(path) >= 4 and path[1] < path[-1]:
                yield frozenset(path)
            return
        for v in adj[path[-1]]:
            if v > start and v not in path and adj[v].isdisjoint(path[1:-1]):
                yield from extend(path + [v])

    for u in range(len(adj)):
        yield from extend([u])


def cliques(adj, chosen, candidates):
    yield chosen
    while candidates:
        v = candidates.pop()
        yield from cliques(adj, chosen | {v}, candidates & adj[v])


def connected(adj, remaining):
    if not remaining:
        return False
    seen = set()
    todo = {min(remaining)}
    while todo:
        v = todo.pop()
        seen.add(v)
        todo.update((adj[v] & remaining) - seen)
    return seen == remaining


def check_bags(adj, bags):
    present = [set() for _ in adj]
    for i, (bag, parent) in enumerate(bags):
        assert parent is None if i == 0 else 0 <= parent < i
        for v in bag:
            present[v].add(i)
        for u, v, w in combinations(bag, 3):
            assert u in adj[v] or u in adj[w] or v in adj[w]
    for u, indices in enumerate(present):
        # A nonempty connected set in a rooted tree has exactly one top node.
        assert sum(bags[i][1] not in indices for i in indices) == 1
        assert all(indices & present[v] for v in adj[u])


def check(k, expected):
    adj, cycles, deleted, bags = build(k)
    vertices = set(range(len(adj)))
    assert all(v not in row and all(v in adj[u] for u in row)
               for v, row in enumerate(adj))
    found = list(holes(adj))
    groups = list(cliques(adj, set(), vertices.copy()))
    assert len(set(found)) == len(found)
    assert len({frozenset(c) for c in groups}) == len(groups)
    assert all(len(h) == 5 for h in found)
    assert all(connected(adj, vertices - c) for c in groups)
    assert len(cycles) == len(deleted) == k
    assert all(c in found for c in cycles)
    for x, y in combinations(cycles, 2):
        assert x.isdisjoint(y) and all(adj[u].isdisjoint(y) for u in x)
    assert all(c in groups for c in deleted)
    remaining = vertices.difference(*deleted)
    assert not any(h <= remaining for h in found)
    check_bags(adj, bags)
    counts = len(adj), sum(map(len, adj)) // 2, len(found), len(groups)
    assert counts == expected, (k, counts, expected)
    print(k, *counts)
    if k == 3:
        survivors = [sum(h.isdisjoint(a | b) for h in found)
                     for a, b in combinations_with_replacement(groups, 2)]
        assert (len(survivors), min(survivors)) == (11476, 1)
        print("pairs", len(survivors), "minimum surviving holes", min(survivors))


def controls():
    adj, _, _, bags = build(1)
    adj[0].add(2)
    adj[2].add(0)
    assert list(holes(adj)) == [{0, 2, 3, 4}]
    adj[0].add(5)
    adj.append({0})
    assert not connected(adj, set(range(1, 6)))
    adj, _, _, bags = build(2)
    bags[0][0].remove(0)  # Lose the only bag covering edge 0--4.
    try:
        check_bags(adj, bags)
    except AssertionError:
        return
    raise AssertionError("missed broken edge coverage")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    print("k vertices edges holes cliques")
    for n, row in enumerate([
        (5, 5, 1, 11), (13, 26, 13, 53), (21, 58, 42, 151),
        (29, 98, 74, 347), (37, 146, 106, 739), (45, 202, 138, 1523),
        (53, 266, 170, 3091),
    ], 1):
        check(n, row)
    controls()
    print("PASS including 3 negative controls")
