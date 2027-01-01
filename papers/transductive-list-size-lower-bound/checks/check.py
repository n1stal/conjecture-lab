from functools import lru_cache
from itertools import product, combinations
from random import Random

if not __debug__:
    raise RuntimeError("Run diagnostics with assertions enabled (no -O).")

def random_matrix(n, L, seed):
    rng = Random(seed)
    return [[0 if j <= i else rng.randrange(1, L + 1)
             for j in range(n)] for i in range(n)]

def valid(word, a):
    return all(not (word[i] == a[i][j] and word[j] == 1)
               for i in range(len(word)) for j in range(i+1, len(word)))

def exact_minimax(words, n, L):
    def rec(V, t):
        if t == n:
            return 0
        buckets = {y: [] for y in range(L+1)}
        for w in V:
            buckets[w[t]].append(w)
        vals = {y: rec(Vy, t+1) for y, Vy in buckets.items() if Vy}
        return min(max(v + int(y == omitted) for y, v in vals.items())
                   for omitted in range(L+1))
    return rec(words, 0)

def forced(a, L):
    n = len(a)
    cut = [[0] + [sum(1 << j for j in range(i+1, n)
                         if a[i][j] == y) for y in range(1, L+1)]
           for i in range(n)]
    @lru_cache(None)
    def rec(mask):
        if not mask:
            return 0
        bit = mask & -mask
        i = bit.bit_length() - 1
        tail = mask ^ bit
        return 1 + min(rec(tail & ~z) for z in cut[i])
    return rec((1 << n)-1), rec.cache_info().currsize

def check_live_prefixes(words, a, L):
    n = len(a)
    visits = 0
    def rec(V, pre, alive):
        nonlocal visits
        if len(pre) == n:
            assert valid(pre, a)
            return
        i = len(pre)
        possible = {w[i] for w in V}
        assert possible == (set(range(L+1)) if i in alive
                            else set(range(L+1)) - {1})
        visits += 1
        for y in (range(L+1) if i in alive else (0,)):
            newpre = pre + (y,)
            assert valid(newpre + (0,) * (n-i-1), a)
            future = {j for j in alive if j > i and y != a[i][j]}
            rec([w for w in V if w[i] == y], newpre, future)
    rec(words, (), set(range(n)))
    return visits

def main():
    cases = total_words = pairs = visits = 0
    for L, maxn in ((2, 8), (3, 7), (4, 6)):
        for n in range(1, maxn + 1):
            for seed in range(4):
                a = random_matrix(n, L, seed + 100*n + 10000*L)
                W = [w for w in product(range(L+1), repeat=n) if valid(w,a)]
                total_words += len(W)
                for i in range(n):
                    assert {w[i] for w in W} == set(range(L+1))
                for i,j in combinations(range(n), 2):
                    assert {(w[i], w[j]) for w in W} == (
                        set(product(range(L+1), repeat=2)) - {(a[i][j], 1)})
                    pairs += 1
                F,_ = forced(a,L)
                optimum = exact_minimax(W,n,L)
                assert F <= optimum <= n
                visits += check_live_prefixes(W,a,L)
                cases += 1
    print("small matrices",cases,"valid words",total_words,
          "pair projections",pairs,"prefix checks",visits)
    for L in (2,4,8):
        for n in (16,20,24,28,32):
            results = [forced(random_matrix(n,L,101+i),L) for i in range(3)]
            vals = [v for v,s in results]
            assert min(vals) >= 1
            print("larger matrices",L,n,"restricted-game lower bounds",vals,
                  "DP states",sum(s for v,s in results))

if __name__ == "__main__":
    main()
