# A closed formula for the principal Möbius function of increasing oscillations

**Jaime Nistal, with OpenAI Codex (AI-assisted mathematical research).**

We derive an unconditional formula for every length of the increasing oscillations studied by Robert Brignall and David Marchant, *The Möbius function of permutations with an indecomposable lower bound* (Discrete Mathematics, 2018; [arXiv:1710.03122v2](https://arxiv.org/abs/1710.03122v2)). Their Theorem 19 gave a recursion; their concluding section discusses the observed bands and a connection with primes. David Marchant's [thesis, Chapter 4](https://oro.open.ac.uk/70775/1/Thesis.pdf#page=77) explicitly identifies explaining that connection as a research direction.

Let `μ_per` be the principal Möbius function of the ordinary permutation-pattern poset, and let `μ_arith` denote the classical arithmetic Möbius function. Define
`J₂(r) = ∑_{d|r} μ_arith(r/d) d²`,
the second Jordan totient, and `C_c(r) = ∑_{d|r, d≡c (mod 3)} μ_arith(r/d)`.
The exact formulas are

```
-μ_per(W_{2r-2}) = J₂(r) − 2φ(r) + C_1(r),   r ≥ 3
 μ_per(W_{2r-1}) = J₂(r) −  φ(r) − C_2(r),   r ≥ 2.
```

The phase-reversed oscillation has the same principal Möbius value. These are formulas for the actual permutation poset, not a surrogate recurrence. The proof starts from normalized deletion of ordinary rank permutations and works through the unique alternating path-component model.

## Conjecture 21

The conjecture as printed is false: `M(16)=60`, `M(13)=42`, so its third-band value `E(16)=15/64` exceeds the asserted higher-band value `O(13)=3/13`.

The printed denominators are likely inconsistent with the numerical estimates in the paper. We also check the natural half-length normalization, without claiming this was the authors' exact intention. It too fails with the original universal quantifier `n≥1`:

- `E_half(22)=87/121` in the first band is larger than `E_half(138)=3408/4761` in the second band.
- Independently, `E_half(16)=15/16` in the third band is larger than `E_half(768)=1435/1536` in the top band.

Thus the result is not just a correction of a printed denominator or a numerical search. The all-length formula provides the exact number-theoretic structure behind the observed behavior. We do not claim the eventual (rather than all-`n`) banding variant is false.

## Verification

- [Full mathematical proof](PROOF.md).
- `Solution.lean`: three selected theorems: the closed formula (both parities and phase symmetry), the exact printed Conjecture 21 disproof, and the half-length-normalized global-band disproof.
- `Challenge.lean`: independent standalone source statement, with exactly the three intentional theorem placeholders.
- All supporting solution modules, including the finite pattern containment and Möbius recursion, are verified in Lean 4.36.0 with pinned mathlib. The selected theorems use only `propext`, `Classical.choice`, and `Quot.sound`. None relies on an assumed paper theorem or a computation axiom.
- Targeted source and literature checks found no earlier Jordan-totient formula; no human endorsement or priority beyond those checks is asserted.
