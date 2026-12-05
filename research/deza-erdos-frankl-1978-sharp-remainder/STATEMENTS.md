# Formal statements and scope

[Primary source: Deza–Erdős–Frankl, “Intersection properties of systems of finite sets” (1978)](https://www.renyi.hu/~p_erdos/1978-12.pdf#page=12), Proc. London Math. Soc. (3) 36 (1978), 369–384. Theorem 8, printed p.371, includes the O(n^(r−1)) remainder under the local property that among every q+1 distinct k-sets there is a pair with intersection size in a fixed L of cardinality r. Remark 4, printed p.380, conjectured omitting the remainder.

| Endpoint | Exact scope |
|---|---|
| [`deza_erdos_frankl1978_remark4_false`](source/DEF1978Final.lean) | Literal negation of the eventual assertion for all fixed admissible k, q and L, using actual finsets on arbitrarily large finite ground sets. |
| [`sharp_remainder_every_r`](source/DEF1978Final.lean) | For each r≥1, q=2, k=2r+2, L={2,4,…,2r}, all even n=8+2m with m≥12r+8 admit an actual uniform family with the literal local pair property and cardinality at least the real conjectured product plus c_r n^(r−1), c_r>0. |
| [`native_exact_count`](source/DEF1978Final.lean) | Actual construction with exact inclusion-exclusion count 2 choose(m+3,r)+choose(m,r−1)−4 choose(m,r−2)−choose(m,r−3), where negative lower indices mean zero. |
| [`four_exact_eventually`](source/DEF1978FourExact.lean) | Exact maximum n−1 for actual 4-uniform local-{2} families on Fin n, n≥193, both parities. The separate upper and odd witness endpoints are listed in ENDPOINTS.txt. |

The manuscript derives the excess leading asymptotic n^(r−1)/(2^(r−1)(r−1)!) from the exact count. The Lean proof gives an explicit positive constant, not a separately formalized leading-coefficient limit. The earlier Theorem 8 upper remainder is credited and not re-proved; all claims here respect its fixed-parameter convention.

Fourteen project modules passed isolated fresh replay, zero warnings; all eight literal endpoints use standard Lean axioms only. See [BUILD-RECORDS.tsv](BUILD-RECORDS.tsv), [FINAL-AXIOMS.txt](FINAL-AXIOMS.txt) and [SEAL.txt](SEAL.txt).
