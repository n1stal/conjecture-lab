# Independent audit of the literal dimension-free simply-rooted stability endpoint

## Scope and source

Tom Eccles, *Stability for the Union-Closed Size Problem*, author's manuscript, [arXiv:1311.2298, §7, p.19](https://arxiv.org/pdf/1311.2298#page=19); [journal DOI](https://doi.org/10.1017/S0963548315000176). The page reference is to the author's preprint. The dimension-free question appears after the distinct numbered Conjecture 1; the two should not be conflated. The goal is universal over all finite dimensions and families, not a large-dimension limit, and asks for positive constants independent of both dimension and number of rows.

The tracked theorem, `EcclesDimensionFree.PolygonFinal.original_dimension_free_literal`, supplies ε=1/16 and δ=1/10000. `Family (Fin n)` is the finite set of actual rows; `weight` sums row cardinalities. `SimplyRooted` requires each nonempty row A to have a root i∈A such that every subset X⊆A containing i is in the family. `rootFamily B i` counts all original rows for which i is a genuine root, without choosing one root or replacing root counts by ordinary membership frequencies. The hypothesis is that each such count is at most ε times the exact family size. The right-hand side is the weight of the actual first |B| rows of the binary colex order on `Fin n`, plus (1−δ)|B|. `literalColexInitial` uses the filter `sum (2^i.val) < m`; the bridge to the bit-count sum is proved for m≤2^n, a condition discharged internally for any actual B. There are no additional density, regularity, or minimum-size hypotheses. The zero-row case is included. This is not a proof of the Frankl half conjecture or a general strong degree-sensitive colex conjecture.

## Exact positive proof audited

The active graph proves original full rooted compression, bad-row bounds, balanced root splitting, a quantitative genuine-origin-cube container for downsets, two restricted lower sets and their Harris–Kleitman intersection bound. The container uses an explicit rational piecewise-linear dyadic potential, not an assumption of logarithmic entropy or a call to a nonformal cube stability theorem. Digital colex recurrences and the literal ordering bridge close the precise comparator. Historical logarithmic, EKL-based and possible external reductions are not imported by the theorem. A manuscript can include such alternative proofs if separately described.

The endpoint local dependency closure was recomputed from source `import` lines. It has 16 project modules, 19 local directed edges and 18 distinct external imports in the pinned mathlib environment. All 16 corresponding checked objects exist. A declaration-text check over this graph found no project declaration of an axiom/constant and no `sorry`, `admit` or `native_decide`. The direct kernel axiom log for the endpoint lists only `propext`, `Classical.choice`, `Quot.sound`.

Exact SHA-256 receipts:

- Literal endpoint source: `b09580f6fe395f3587f32c89d1891357d55ed766e9da8d6de254bcf52701b391`
- Literal endpoint checked object: `a8e15ec9f6964c7a4de36da02adbcb203e946cb53d1e0d799fc5361c61f0a167`
- Literal endpoint original strict axiom log: `f3d180c1c049e5b4be5a1cad5b7e6ac076fa3b0af0764a74d82abec116248b92`
- Sorted 16 module/source/checked-object manifest: `be2b0684b834afd5fa58a4b7e164572f9d67cb188d9a40bad51e476f338cb1d9`; each row `module<TAB>source_sha<TAB>object_sha<LF>`.

This audit independently inspected the actual dependency path, proof hypotheses, source definitions, resulting checked objects and original axiom output. It did not launch a second clean compiler build. The separate seven-row counterexample and its infinite propagation are not premises of this positive theorem.

## Priority limits

The original paper's existing stability estimate is dimension-dependent. The later [Ellis–Keller–Lifshitz edge-isoperimetric stability theorem](https://arxiv.org/abs/1612.06680) is important related prior art, not a theorem stated in these original rooted-channel terms. Along with a separate rooted argument it also offers an alternative route. Targeted searches for earlier explicit formulations/solutions and corrections found no earlier explicit settlement of the author's question; this is not exhaustive proof of novelty. The source assertion is about the publicly inspected author preprint; no claim is made about identical pagination of the final journal typesetting. Recheck literature and invite specialist review before claiming historical priority.
