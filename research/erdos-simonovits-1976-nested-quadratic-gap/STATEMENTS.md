# Actual theorem crosswalk

Original [P. Erdős, Problems and results in graph theory and combinatorial analysis, Congressus Numerantium XV (1976), 169–192](https://www.renyi.hu/~p_erdos/1976-36.pdf#page=15), Problem 19 printed p.183, second question: equivalent bipartite pattern graphs on k vertices, one obtained by adding edges to the other. The suggested universal linear bound on additional edges is false.

[ES1976GapFinal.lean](source/ES1976GapFinal.lean) uses actual Mathlib SimpleGraph (Fin k), native edgeFinset cardinality and IsBipartite, and native ordinary extremalNumber n (arbitrary host graphs, not bipartite-host extremal numbers). The compared graphs are on the same vertex set, have no isolated vertices and are nested. For fixed k the equality is exact for every sufficiently large host order n.

- `ErdosSimonovits1976.erdos_simonovits1976_nested_quadratic_gap`: for every k≥12, graphs G₁≤G₂ as above such that k²≤288(e(G₂)−e(G₁)).
- `ErdosSimonovits1976.bipartite_nested_gap_upper`: universal upper 4(e(G₂)−e(G₁))≤k² for bipartite G₂.
- `ErdosSimonovits1976.erdos_simonovits1976_no_linear_gap`: every natural proposed linear constant B fails for some k with actual nested graphs and exact eventual extremal equality.

Supporting sources prove the required Kővári–Sós–Turán exponent upper, random deletion lower via a finite label model, dominant-component equality, and same-order construction. Both graphs may be disconnected, as the original question allows. No exact optimal coefficient, connected version, or separate first common-subgraph question is claimed.
