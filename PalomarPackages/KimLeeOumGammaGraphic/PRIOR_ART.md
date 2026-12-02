# Source and priority audit (2 December 2026)

Primary source:
- D. Kim, D. Lee, S.-i. Oum, “Γ-graphic delta-matroids and their applications,” Combinatorica 43 (2023); arXiv:2104.11383, latest text <https://arxiv.org/html/2104.11383>. Conjecture 1.9, lines 120–123, asks for the exact elementary-abelian / finite-field extension-degree characterization.
- The earlier ISAAC 2021 paper <https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ISAAC.2021.70> contains this as Conjecture 9.

Existing results and claims:
- Theorem 1.6 of the original article proves sufficiency for an additive embedding of Γ in F, in particular for k≤ℓ.
- Theorem 1.7 and Corollary 1.8(ii) prove that universal representability forces an elementary abelian p-group and field of characteristic p, not yet k≤ℓ.
- Proposition 2.3 proves untwisting when the delta-matroid is normal; our checked proof independently constructs the signed pivot matrix.
- The graphic delta-matroid definition uses a vertex-labelled graph, not an edge-gain graph. The source's exception for entirely zero-labelled components never occurs in our construction, because adjacent enumeration differences cannot be zero.
- The 2024 related group-labelled-matroid paper arXiv:2402.16259 cites Γ-graphic delta-matroids but concerns separate basis problems; no matching solution surfaced.

Targeted searches for the authors/title, either conjecture number, "cycle", "uniform matroid", field cardinality, projective-line obstruction, and public AI conjecture registries found no prior resolution. MathDB entry <https://mathdb.com/p/350503/characterization-of-finite-fields-representing-all-graphic-d> still records the missing inequality as an open conjecture. These searches do not establish exhaustive worldwide priority.

The novel result is the cyclic enumeration obstruction, which supplies the missing necessity and is stronger than the required rank comparison. The final mathematical conjunction with the known sufficiency and known group/field-type necessity closes the named conjecture. Distinguish the verified new implication from the already-published implications, which are not claimed as new or Lean formalized.
