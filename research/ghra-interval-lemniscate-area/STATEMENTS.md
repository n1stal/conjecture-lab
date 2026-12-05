# Exact source and theorem scope

Original [Subhajit Ghosh and Koushik Ramachandran, A note on the Erdős minimal area problem, arXiv:2604.03036v3, §4, p.10](https://arxiv.org/pdf/2604.03036v3#page=10), Theorem 4.1 and Remark 4.2. Theorem 4.1 proves an upper bound c₁/n for the interval-constrained minimum; Remark 4.2 proposes a matching lower bound. The elementary explicit construction disproves the latter. Theorem 4.1 and the separate estimate for the unmodified Chebyshev sequence in Remark 4.4 remain valid.

source/IntervalBase.lean defines the actual Polynomial ℂ, monicity/natDegree, all IsRoot constrained to a real point of [−2,2], the strict sublevel unitSet and Lebesgue volume.toReal. The witness moves initial Chebyshev zeros to −2 with multiplicities retained. The infimum intervalMinimum quantifies all admissible polynomials.

Three terminal endpoints in source/IntervalFinal.lean:
- GhRaInterval2026.intervalMinimum_subsequence: every m≥61 has intervalMinimum(m⁷)≤(256π⁵+1440)/m⁸.
- GhRaInterval2026.interval_counterexamples_arbitrarily_large: each c>0 and N has actual n≥N,n>0 and actual monic P of degree n with all roots in [−2,2] and strict sublevel area<c/n.
- GhRaInterval2026.ghosh_ramachandran_remark42_false: ¬∃c>0,∃N,∀n≥N,c/n≤intervalMinimum n.

All three exact declarations have only the standard three Lean axioms. No stronger all-degree order or other compact-set question is asserted.
