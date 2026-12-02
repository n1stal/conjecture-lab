# Counterexample to Castaño-Bernard–Luca Conjecture 1

We construct an infinite set of positive integers containing 1 that satisfies every Bateman–Erdős property P_j, yet its restricted partition function has strictly log-convex triples at arbitrarily large indices. This disproves Conjecture 1 already at k=0, because the conjectured eventual strict decrease of the ratio is equivalent to eventual strict log-concavity.

- **Source:** Carlos Castaño-Bernard and Florian Luca, *On Petersson's partition limit formula*, International Journal of Number Theory 17 (2021), 1365–1378, Section 4, Conjecture 1 ([DOI](https://doi.org/10.1142/S1793042121500408); [arXiv:2011.14601v1](https://arxiv.org/abs/2011.14601v1)).
- **Scope:** This is a disproof of the stated universal conjecture, not a disproof of Petersson's limit formula nor of Grosswald's separate conjecture. It is one infinite counterexample with infinitely many failing adjacent indices, not a single finite numerical violation.
- **Proof:** [PROOF.md](PROOF.md)
- **Verified statements:** `CBL.conjecture_1_false` gives the original k=0 ratio-language disproof. `CBL.infinitely_many_logconvex_indices` gives the stronger failure of non-strict log-concavity at arbitrarily large indices.
- **Source model:** `restrictedCount` enumerates the nonunit multiplicities in decreasing allowed-part order with a unique residual multiplicity of ones. `CBLFidelity.lean` proves the enumeration has exactly the correct cardinality and no duplicates. `PropertyP` formalizes cardinality and gcd after arbitrary finite deletion. The ratio is rational with positive denominators.
- **Verification:** Lean 4.36.0 and pinned Mathlib; `lake build Solution`. Solution uses only standard Lean axioms and no placeholders.
- **Authorship:** Jaime Nistal directed and sponsored this work; OpenAI Codex AI agents developed and checked the mathematics. No endorsement or human peer review is claimed.
