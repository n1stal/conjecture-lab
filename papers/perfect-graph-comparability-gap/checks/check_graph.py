"""Check graph.json against the definitions, without using controls.py.

Usage: python3 check_graph.py graph.json   (standard library, assertions enabled)
"""
from itertools import combinations, product
import json
import sys

g = json.load(open(sys.argv[1]))
V, s, n = g['vertices'], g['s'], len(g['vertices'])
E = set(map(tuple, g['edges']))
adj = [set() for _ in V]
for u, v in E:
    assert 0 <= u < v < n
    adj[u].add(v)
    adj[v].add(u)
print('vertices', n, 'edges', len(E))


def edge(a, b):
    return min(a, b), max(a, b)


def transitive(arcs):
    out = [set() for _ in V]
    for u, v in arcs:
        out[u].add(v)
    return all(u not in out[v] and out[v] <= out[u] for u in range(n) for v in out[u])


# Two comparability graphs cover every edge.
cover = [[tuple(a) for a in g[name]] for name in ('row_arcs', 'column_arcs')]
sides = [{edge(u, v) for u, v in arcs} for arcs in cover]
assert sides[0] | sides[1] == E
assert all(len(side) == len(arcs) for side, arcs in zip(sides, cover))
assert all(transitive(arcs) for arcs in cover)
print('two transitive orientations cover all edges')

# Three comparability graphs partition the edges.
P = [set(map(tuple, part)) for part in g['partition']]
assert P[0] | P[1] | P[2] == E and sum(map(len, P)) == len(E)
is_core = [v[0] == 'core' for v in V]
assert transitive(P[0])
assert transitive([(u, v) if V[u][1] < V[v][1] else (v, u) for u, v in P[1]])
assert transitive([(u, v) if is_core[u] else (v, u) for u, v in P[2]])
print('three transitive orientations partition the edges')

# Perfection: a line graph of a bipartite multigraph plus simplicial vertices.
core = [i for i in range(n) if is_core[i]]
for a, b in combinations(core, 2):
    assert (b in adj[a]) == (V[a][1] == V[b][1] or V[a][2] == V[b][2])
for v in range(n):
    if not is_core[v]:
        assert all(is_core[u] for u in adj[v])
        assert all(b in adj[a] for a, b in combinations(adj[v], 2))
print('line-graph core', len(core), 'simplicial attachments', n - len(core))


# The six-vertex gadget: try every orientation of F and of F minus xy.
def orientations(edges):
    total = 0
    for flips in product((0, 1), repeat=len(edges)):
        arcs = {(v, u) if flip else (u, v) for (u, v), flip in zip(edges, flips)}
        total += all((u, x) in arcs for u, v in arcs for w, x in arcs if v == w)
    return total


x, y, z, w, a, b = range(6)
F = [(x, y), (x, z), (x, w), (y, z), (y, w), (z, w), (y, a), (z, a), (y, b), (w, b)]
found = orientations(F), orientations(F[1:])
assert found == (4, 0)
print('transitive orientations of F', found[0], 'and of F minus xy', found[1])

# Every required copy of F is induced in the graph.
cell = {tuple(V[i][1:]): i for i in core}
attached = {tuple(V[i][1:]): i for i in range(n) if not is_core[i]}
copies = 0
for axis, i in product((0, 1), range(s)):
    def at(j, t):
        return cell[(i, j, t) if axis == 0 else (j, i, t)]
    for h, j, k in combinations(range(s), 3):
        W = [at(h, 1), at(h, 0), at(j, 0), at(k, 2),
             attached[axis, i, h, j, k, 0], attached[axis, i, h, j, k, 1]]
        assert {(p, q) for p, q in combinations(range(6), 2) if W[q] in adj[W[p]]} == set(F)
        copies += 1
print('induced copies of F', copies)
