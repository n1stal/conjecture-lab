"""Literal finite audit for the bull-free chordal cycle-extension proof.

Checks every unlabeled graph on at most seven vertices. The optional argument
is a local copy of the exact NetworkX 3.5 atlas.dat.gz; otherwise fetch it.
The mathematical statement is established separately by the proof.
"""
from collections import Counter
import gzip
import hashlib
from itertools import combinations
import re
import sys
import urllib.request

ATLAS = "https://raw.githubusercontent.com/networkx/networkx/networkx-3.5/networkx/generators/atlas.dat.gz"
ATLAS_SHA256 = "73fc416df0164923607751cb759f4ae81deb5f6550bf25be59c86de3b747e41d"


def bits(s):
    while s:
        b = s & -s
        yield b
        s ^= b


def graph(n, edges):
    adj = [0] * n
    for i, j in edges:
        assert i != j
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    return adj


def chordal(adj):
    # Literal recursive simplicial deletion; not any structural lemma in proof.
    s = (1 << len(adj)) - 1
    while s:
        for i in bits(s):
            neigh = adj[i.bit_length() - 1] & s
            if all(not ((neigh ^ j) & ~adj[j.bit_length() - 1]) for j in bits(neigh)):
                s ^= i
                break
        else:
            return False
    return True


def bull_witness(adj):
    n = len(adj)
    for tri in combinations(range(n), 3):
        if not all(adj[i] & (1 << j) for i, j in combinations(tri, 2)):
            continue
        t = sum(1 << i for i in tri)
        leaves = [(i, adj[i] & t) for i in range(n) if not t & (1 << i) and (adj[i] & t).bit_count() == 1]
        for (u, a), (v, b) in combinations(leaves, 2):
            if a != b and not adj[u] & (1 << v):
                return (*tri, u, v)
    return None


def spanning(adj, paths=True):
    size = 1 << len(adj)
    ends, rooted = [0] * size, [0] * size
    cyc = [False] * size
    for s in range(1, size):
        r = s & -s
        if r == s:
            ends[s] = rooted[s] = s
            continue
        for v in bits(s):
            a = adj[v.bit_length()-1]
            if paths and ends[s ^ v] & a:
                ends[s] |= v
            if v != r and rooted[s ^ v] & a:
                rooted[s] |= v
        cyc[s] = s.bit_count() >= 3 and bool(rooted[s] & adj[r.bit_length()-1])
    return ends, cyc


def min_cover(ends):
    p = [0] * len(ends)
    for s in range(1, len(ends)):
        if ends[s]:
            p[s] = 1
            continue
        p[s] = s.bit_count()
        r = s & -s
        t = s
        while t:
            if t & r and ends[t]:
                p[s] = min(p[s], 1 + p[s ^ t])
            t = (t - 1) & s
    return p


def check(adj, ct):
    ends, cyc = spanning(adj)
    p = min_cover(ends)
    full = len(ends) - 1
    ct['path_selected_sets'] += full
    for s in range(full):
        if p[full] <= p[s]:
            ct['path_accessibility_premises'] += 1
            assert any(p[s | b] <= p[s] for b in bits(full ^ s)), (adj, s, p)
    if not cyc[full]:
        return
    ct['hamiltonian'] += 1
    joined = 0
    for s in range(1, full + 1):
        if not cyc[s]:
            continue
        if s.bit_count() == 3:
            joined |= s
        if s != full:
            ct['extendable_cycles'] += 1
            assert any(cyc[s | b] for b in bits(full ^ s)), (adj, s)
    assert joined == full
    ct['vertices_in_triangles'] += len(adj)


def laf_seam_sher_control():
    k = 3
    # indices of u1,u2,u3,z,v3,v2,v1,x1,x2,x3,w1,...,w5
    base = [(a, a + 1) for a in range(2*k)]
    base.extend(combinations(range(2*k + 1, 3*k + 1), 2))
    base.extend((a, x) for a in range(2*k + 1) for x in range(2*k + 1, 3*k + 1))
    heavy = [(i, 2*k + 1 + i) for i in range(k)]
    heavy.extend((2*k-i, 2*k + 1 + i) for i in range(k - 1))
    base.extend((v, 3*k + 1 + j) for j, pair in enumerate(heavy) for v in pair)
    adj = graph(5*k, base)
    assert chordal(adj)
    b = bull_witness(adj)
    assert b is not None
    _, cycles = spanning(adj, paths=False)
    m = (1 << len(adj)) - 1
    s = m ^ (1 << k) ^ (1 << (k + 1))
    assert cycles[m] and cycles[s]
    assert not any(cycles[s | b2] for b2 in bits(m ^ s))
    assert all(cycles[s2] for s2 in (s, m))
    return {'vertices': len(adj), 'edges': len(base), 'bull': b,
            'cycle_mask': s, 'extender_masks': [s | b2 for b2 in bits(m ^ s)],
            'full_mask': m}


def cliqueblow(adj, capacities):
    n = len(adj)
    owner = [i for i in range(n) for _ in range(capacities[i])]
    return graph(len(owner), ((i,j) for i,j in combinations(range(len(owner)),2)
                              if owner[i]==owner[j] or adj[owner[i]] & (1<<owner[j])))


def main():
    if len(sys.argv) > 1:
        with open(sys.argv[1], 'rb') as f:
            raw = f.read()
    else:
        with urllib.request.urlopen(ATLAS, timeout=30) as f:
            raw = f.read()
    assert hashlib.sha256(raw).hexdigest() == ATLAS_SHA256
    atlas = gzip.decompress(raw).decode()
    cs, trees = Counter(), []
    for z in re.split(r'^GRAPH (\d+)\n', atlas, flags=re.M)[2::2]:
        head, *es = z.strip().splitlines()
        assert head.startswith('NODES ')
        n = int(head[6:])
        edges = [tuple(map(int, e.split())) for e in es]
        ct = graph(n, edges)
        cs['all_atlas'] += 1
        if not chordal(ct):
            continue
        cs['chordal_atlas'] += 1
        if bull_witness(ct):
            continue
        cs['bull_free_chordal_atlas'] += 1
        check(ct, cs)
        if 2 <= n <= 6 and len(edges) == n - 1:
            seen, w = 1, 1
            while w:
                b = w & -w
                w ^= b
                nnew = ct[b.bit_length()-1] & ~seen
                w |= nnew
                seen |= nnew
            if seen == (1 << n)-1:
                trees.append(ct)
    assert cs['all_atlas'] == 1253
    import itertools
    bs = Counter()
    for tree in trees:
        for c in itertools.product(range(1,4), repeat=len(tree)):
            if sum(c) > 10:
                continue
            bs['tree_blowups'] += 1
            check(cliqueblow(tree,c), bs)
    print('atlas_data_sha256', hashlib.sha256(raw).hexdigest())
    print('atlas', dict(cs))
    print('clique_blowups_of_atlas_trees', dict(bs))
    print('negative_control_with_bull_allowed', laf_seam_sher_control())


if __name__ == '__main__':
    main()

