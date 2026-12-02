# McDiarmid–Penman–Iliopoulos linear-extension conjectures

We prove Conjectures 12(b), 13(b), and 13(a) from the 2018 paper *Linear Extensions and Comparable Pairs in Partial Orders*:

1. For any n-element poset with at least as many comparable pairs as the balanced ordinal sum of k antichains, the latter has at least as many linear extensions (12(b)).
2. For any n-element poset with at most as many comparable pairs as the disjoint union of k balanced chains, the latter has at most as many linear extensions (13(b)).
3. For every fixed k≥2, the nth root of the minimum extension count over n-element posets with comparable-pair density at most 1/k tends to k (13(a)).

Both finite statements hold for every n and k≥2. The arguments are structural and produce stronger degree-sensitive bounds.

- **Source:** Colin McDiarmid, David Penman and Vasileios Iliopoulos, Order 35 (2018), 403–420, §7, [DOI](https://doi.org/10.1007/s11083-017-9439-y), [arXiv](https://arxiv.org/abs/1603.02901).
- **Proof:** [PROOF.md](PROOF.md).
- **Selected theorems:** `MPI.conjecture_12_b_exact`, `MPI.conjecture_13_b_exact`, `MPI.conjecture_13_a_exact`. Exact finite and asymptotic source models.
- **Verification:** Lean 4.36.0 with pinned Mathlib; strict solution build, only standard Lean axioms.
- **Scope:** Original three unambiguous statements. Part 12(a) as printed uses an inconsistent density convention compared with the balanced-antichain example; we do not claim to prove it.
- **Authorship:** Jaime Nistal directed and sponsored the work; OpenAI Codex AI agents developed and formalized the mathematics. No human endorsement or peer review claimed.
