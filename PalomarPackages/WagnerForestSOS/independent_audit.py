"""Independent literal expansion of Erickson (2012), Conjecture 1.3.
This script uses DFS cycles and nested polynomial products, not the
Lean coefficient/pair implementation. It is supplementary to Lean.
"""
from collections import Counter, defaultdict

edges = [(0,3),(0,6),(1,3),(1,5),(1,7),(2,3),(2,4),(2,7),(4,5),(5,6),(6,7),(0,4)]
rows = {3252,3255,3984,7656,7734,9843,9844,22963,22972,27310,27319,27391,27400,
        29497,29524,29767,9870,27337,27418,29533,9759,9762,28795,28714}
alt_rows = {3252,3981,3984,7653,7734,9759,22639,22963,26365,27310,27400,
            28714,28795,29281,29524}
adj = [[] for _ in range(8)]
for i,(u,v) in enumerate(edges):
    adj[u].append((v,i)); adj[v].append((u,i))
cycles = set()
def dfs(v, start, seen, mask):
    for u,i in adj[v]:
        if u == start and len(seen) >= 3:
            cycles.add(mask | 1<<i)
        elif u not in seen and u >= start:
            dfs(u, start, seen|{u}, mask|1<<i)
for v in range(8):
    dfs(v,v,{v},0)
assert len(cycles) == 29
assert cycles == {180,364,472,527,699,867,983,1047,1187,1403,1487,1560,1708,
                  1908,1984,2145,2261,2317,2489,2670,2778,2818,3190,3266,
                  3354,3502,3789,3861,4001}

Z = [sum(3**i for i in range(10) if a>>i&1) for a in range(1024)]
def forest(A):
    return not any((C&A) == C for C in cycles)
Fs = [[a for a in range(1024) if forest(a|T)] for T in [0,1024,2048,3072]]
L = Counter()
for a in Fs[1]:
    for b in Fs[2]:
        L[Z[a]+Z[b]] += 1
for a in Fs[0]:
    for b in Fs[3]:
        L[Z[a]+Z[b]] -= 1

terms = defaultdict(list)
for a in Fs[0]:
    cs = [C for C in cycles if C&(a|3072) == C]
    if len(cs) != 1 or cs[0]&3072 != 3072:
        continue
    c = cs[0]
    s = c^3072
    while True:
        terms[s].append((a,c))
        if s == 0:
            break
        s = (s-1)&(c^3072)

def audit(selected):
    rhs = 0
    diagonal = 0
    incidence = Counter()
    for s, As in terms.items():
        for a,c in As:
            for b,d in As:
                if Z[s]+Z[a^s]+Z[b^s] not in selected:
                    continue
                rhs += 1
                if c == d:
                    diagonal += 1
                else:
                    incidence[s,c] += 1
                    incidence[s,d] += 1
    lhs = sum(L[z] for z in selected)
    assert all(v%4 == 0 for v in incidence.values())
    assert (rhs-lhs)%8 != 0
    print(len(selected), lhs, rhs, diagonal, len(incidence), Counter(v%4 for v in incidence.values()))

audit(rows)
audit(alt_rows)

p = (0,2,5,1,4,3,7,6)
as_set = lambda es: {tuple(sorted(e)) for e in es}
assert as_set((p[u],p[v]) for u,v in edges) == as_set(
    [(i,(i+1)%8) for i in range(8)] + [(i,i+4) for i in range(4)])
print("Möbius ladder exact, perm", p, "marked images", (p[6],p[7]), (p[0],p[4]))
