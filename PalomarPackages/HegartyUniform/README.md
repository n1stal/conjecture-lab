# Uniform one-sided dilates (Hegarty–Ognissanti Remark 5.2)

**Jaime Nistal, with OpenAI Codex (AI research and formalization)**

For every finite set A of nonnegative integers containing zero,

```
|(4A − A) ∩ ℤ_{>0}| ≥ 4|A| − 18433.
```

This proves the absolute-bound question in [Hegarty–Ognissanti, arXiv:2611.41617v1, Remark 5.2](https://arxiv.org/html/2611.41617v1#S5). Their error term was O(s^(4/5)); [Eriksson's subsequent result](https://doi.org/10.5281/zenodo.24731715) was O(log s). The new proof obtains an absolute constant. The mixed-dilate lemma is reproved in Lean without assumptions.

- `PROOF.md`: full mathematical proof, including the stability corollary.
- `Challenge.lean`: independent exact statements selected by the comparator.
- `Solution.lean`: unconditional Lean theorems `remark_5_2` and `explicit_uniform_bound`.
- `HegartySharper.lean`: tighter uniform constant 18433.
- `HegartyUniform.lean`: original uniform bound 24576 and translated threshold corollary used in stability.
- `HegartyStability.lean`: mechanically verified quantitative implication from the source's established asymptotic theorem to Conjecture 1.3.

**Scope:** the two comparator targets are unconditional. The additional stability result is a Lean implication with the cited prior Theorem 1.2 as an explicit hypothesis; that prior theorem is not formalized here. No custom axioms or solution placeholders.

Build: `lake build Solution` on Lean 4.36.0 and pinned Mathlib.
