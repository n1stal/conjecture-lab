"""Exact AP contact check with rational planes; no floating point or slice formula."""
from itertools import combinations
from fractions import Fraction as Q


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def cross(a, b):
    return tuple(a[i-2] * b[i-1] - a[i-1] * b[i-2] for i in range(3))


def det(a, b, c):
    return dot(a, cross(b, c))


def intersection(halfspaces):
    # Planes normalized to have right side 1, so zero is strictly inside.
    vertices = set()
    for a, b, c in combinations(halfspaces, 3):
        d = det(a, b, c)
        if d:
            p = tuple(Q(x + y + z, d) for x, y, z in
                      zip(cross(b, c), cross(c, a), cross(a, b)))
            if all(dot(u, p) <= 1 for u in halfspaces):
                vertices.add(p)
    return sorted(vertices)


def facet(vertices, u):
    # Planar monotone-chain hull on each face.
    i = next(j for j in range(3) if u[j])
    j, k = (i + 1) % 3, (i + 2) % 3
    v = sorted((p for p in vertices if dot(u, p) == 1),
               key=lambda p: (p[j], p[k]))
    if len(v) < 3:
        return []

    def turn(a, b, c):
        return ((b[j] - a[j]) * (c[k] - a[k])
                - (b[k] - a[k]) * (c[j] - a[j]))

    def lower(points):
        hull = []
        for p in points:
            while len(hull) > 1 and turn(hull[-2], hull[-1], p) <= 0:
                hull.pop()
            hull.append(p)
        return hull[:-1]

    return lower(v) + lower(reversed(v))


def volume(H):
    v = intersection(H)
    six = Q(0)
    for u in H:
        face = facet(v, u)
        for j in range(1, len(face) - 1):
            six += abs(det(face[0], face[j], face[j+1]))
    return six / 6


def body():
    halfspaces = set()
    for sign in [-1, 1]:
        halfspaces.add((Q(1), 0, Q(sign)))
        for bit in [-1, 1]:
            halfspaces.add((Q(-2, 3), Q(bit), sign * Q(2, 3)))
    return halfspaces


def competitor(H, s, t, shift=Q(-1, 2)):
    # M=R_t S_s where R_t is lower shear. Compare C intersect (M b - M C)
    # with b=(shift,0,0); negative-image planes have right side 1 - n.b.
    images = set()
    for x, y, z in H:
        rhs = Q(1) - shift*x
        assert rhs > 0
        images.add(((-(1+s*t)*x + t*y)/rhs, (s*x-y)/rhs, -z/rhs))
    return volume(H | images)


if __name__ == "__main__":
    H = body()
    assert len(intersection(H)) == 5
    assert volume(H) == Q(125,36)
    base=competitor(H,0,0,Q(0))
    assert base==Q(20,9)
    eps=Q(1,1000)
    s=Q(3,2)
    c=1+Q(9,4)*eps**2
    beta=Q(1041,1000)
    shear=competitor(H,s,0)
    assert shear==Q(125,54)==Q(25,24)*base
    shift=Q(-1,2)/c
    physical=competitor(H,s,s*eps**2,shift)
    assert physical==competitor(H,-s,-s*eps**2,shift)
    assert physical>=shear/c**3>beta*base
    assert competitor(H,s,s)<base  # negative control: no axis change
    assert volume(H)/base==Q(25,16)
    assert Q(5,2)*Q(10,3)*Q(5,2)<10*base
    assert beta**100>Q(25,16)**9
    assert 10**20>2**9*9**18
    assert 100**700>2**300*9**63*91**637
    assert 5**70>2**93*3**42
    print("PASS", base, shear, physical, float(physical/base))
