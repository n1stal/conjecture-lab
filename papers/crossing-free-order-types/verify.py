#!/usr/bin/env python3
"""Integer proof checks; Python 3 standard library only."""
from itertools import combinations, product

P = ((0, 15), (8, 15), (7, 11), (2, 0), (3, 16), (1, 8),
     (6, 12), (17, 12), (0, 5), (14, 2), (8, 9))
MOVES = (((0, 6, 7), 0, (0, 11)), ((1, 2, 3), 3, (3, -8)),
         ((1, 6, 8), 8, (-1, 1)), ((2, 4, 9), 9, (12, 5)),
         ((3, 4, 5), 5, (3, 9)), ((7, 8, 10), 10, (8, 8)))


def det(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])


def oriented(points):
    return tuple((t, det(*(points[i] for i in t)))
                 for t in combinations(range(len(points)), 3))


def moved(points, j, q):
    return points[:j] + (q,) + points[j+1:]


def checked_delta(points, altered, expected_triple):
    base, now = oriented(points), oriented(altered)
    assert min(min(abs(a) for _, a in base), min(abs(b) for _, b in now)) > 0
    assert tuple(t for (t, a), (_, b) in zip(base, now) if a*b < 0) == (expected_triple,)
    return (dict(base)[expected_triple], dict(now)[expected_triple],
            min(a*b for (t, a), (_, b) in zip(base, now) if t != expected_triple))


def crosses(e, f):
    a, b = (P[i] for i in e)
    c, d = (P[i] for i in f)
    return det(a, b, c)*det(a, b, d) < 0 and det(c, d, a)*det(c, d, b) < 0


# Every ordered listed pair is a true proper crossing. These are sufficient for
# the three certificate branches in the paper.
PAIRS = (((0,6),(3,4)), ((0,6),(4,5)), ((0,6),(1,8)), ((3,5),(6,8)),
         ((1,6),(2,4)), ((1,6),(4,9)), ((3,5),(7,8)), ((3,5),(8,10)),
         ((2,9),(7,10)), ((0,7),(1,6)), ((0,7),(1,8)), ((0,7),(3,4)),
         ((0,7),(4,5)), ((6,8),(3,5)), ((6,7),(1,2)), ((6,7),(1,3)),
         ((6,7),(2,4)), ((6,7),(4,9)), ((2,3),(7,8)), ((2,3),(8,10)))


def projection(a):
    return 31*a[0] + 4*a[1]


def projection_order(points):
    values = tuple(map(projection, points))
    assert len(set(values)) == len(points)
    return tuple(sorted(range(len(points)), key=values.__getitem__))


def main():
    proj_order = projection_order(P)
    for t, j, q in MOVES:
        Q = moved(P, j, q)
        signs = checked_delta(P, Q, t)
        assert projection_order(Q) == proj_order
        print(f'{t} move {j} to {q}: target {signs[:2]}, min unchanged determinant product {signs[2]}')
    print('shared projection order:', proj_order)
    assert all(crosses(e,f) for e,f in PAIRS)
    clauses = tuple(tuple(combinations(t, 2)) for t, _, _ in MOVES)
    def plane(picks):
        return all(not crosses(e,f) for e,f in combinations(picks,2))
    assert all(not plane(picks) for picks in product(*clauses))
    omit = tuple(sum(map(plane, product(*(g for i,g in enumerate(clauses) if i!=j))))
                 for j in range(len(clauses)))
    assert omit == (8,3,2,8,7,8)
    print('hand certificate crossings:', len(PAIRS), '; exhaustive choices: 729; omit counts:', omit)
    try:
        checked_delta(P, P, MOVES[0][0])
    except AssertionError:
        print('negative control: replacement by the original point rejected')
    else:
        raise AssertionError('missing flip accepted')

    def phi(p):
        x,y = p
        return (4*x-31*y,31*x+4*y)

    # Stress test instances of the extension proof with integer centres.
    for n in (11, 12, 22, 23, 35, 44):
        k, r = divmod(n, len(P)); m = k+r
        A = 4096*(m+1); S = 10**7*(m+1)**2
        def at(i, p):
            x,y = phi(p)
            return (S*A*i+x, S*i*i+y)
        points = tuple(at(i,p) for i in range(k) for p in P) + tuple(at(i,(0,0)) for i in range(k,m))
        for i in range(k):
            for t, j, q in MOVES:
                Q = moved(points, 11*i+j, at(i,q))
                checked_delta(points, Q, tuple(11*i+u for u in t))
        print(f'extension fixture: n={n}, local witnesses={6*k}, all exact')


if __name__ == '__main__':
    main()
