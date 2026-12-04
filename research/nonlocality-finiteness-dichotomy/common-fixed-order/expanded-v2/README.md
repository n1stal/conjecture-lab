# Exact interconversion of nonlocal boxes

Jaime Nistal, 4 December 2026. Mathematical research and formal verification developed with substantial AI assistance from OpenAI Codex.

## Scope

1. **A common predetermined definite order.** For independent binary-input d_j-boxes, d_j≥2, and e≥2, exact e-box simulation with almost-sure finite local stopping is possible iff e divides some finite prefix product of the d_j. Arbitrary adaptive local inputs and arbitrary ordinary probability laws of shared/private classical tapes are allowed. Necessity does not require finite expected stopping time. Thus exact PR→mod 3 with this common order is impossible. This answers the common-definite-order version of the first question in Bodor–Kálmán–Koniorczyk (PRA106,012223, 2022).

2. **Finite arbitrary local orders.** With finitely many distinct labeled resources of alphabet product D, exact arbitrary finite crossed/adaptive local decision trees require e|D. If e does not divide D, the actual average-input total variation error is ≥1/(4D). The proof reconstructs the physical labeled transcript in both directions using local trees. This denominator lower bound is not an obstruction to unbounded crossed use. The mean error optimum is attained by the known mixed-radix carry and a shared additive residue. The mathematical worst-input equalization uses an additional external-input twirl.

3. **A genuinely output-dependent three-PR query order.** Bob queries all three labels in a fixed order; Alice's final two labels are queried in one of two orders determined by her first outcome. The eight-history table gives exactly six legal successful histories and two joint failures, with local synchronized flags. Repeat on failure using fresh boxes. The resulting output is exactly mod 3, with expected four distinct PR resources and almost-sure termination. This is an explicit affirmative example for the three-box output-dependent-order question in BKK §IV, not an improvement over their crossed two-box protocol and not a claim involving coherent indefinite causal order.

All three components above now have actual Lean source endpoints. The finite arbitrary-order theorem is directly formalized for deterministic distinct-label local trees (randomized mixtures are a mathematical corollary by support error). The repeated three-box calculation checks the actual single-trial law and the exact geometric stopping/output sums; independent fresh rounds realize those sums.

The main source is A. Bodor, O. Kálmán and M. Koniorczyk, Error-free interconversion of nonlocal boxes, Phys. Rev. A 106, 012223 (2022), arXiv:2201.09554v2, §I p.2 and §IV p.5. DOI https://doi.org/10.1103/PhysRevA.106.012223 . Barrett et al. (PRA71 022101, 2005), Protocols 1–3, are credited for product/divisor carries and finite approximations; Dupuis et al. (JMP48 082107, 2007) for finite nonuniversality. Prior literature search was bounded, not an exhaustive priority proof.

The optimal expected PR→mod d and general exact finite-expected nonsignalling universality results belong to the separate grouped nonlocality packages. We do not claim their proofs as part of this 16-module package.

## Verification

Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, all modules in MODULES.txt. All sixteen passed with -DwarningAsError=true -j1 -M2500; the fresh isolated source-only replay used no staged local objects and the exact pinned Mathlib cache. Every staged and fresh .olean SHA-256 is byte-identical. See receipts/FRESH-RECEIPTS.json and FRESH-REPLAY.log. No compiled object is included. Run python3 check-manifest.py to check the sealed payload; replay-portable.sh describes a fresh Lean replay with the pinned project dependencies.

Principal endpoints in SameOrderBox:
- same_order_exact_iff / probability_tapes_same_order_exact_iff / randomized_same_order_exact_iff: actual stable halting and exact finite-cylinder probabilities, arbitrary probability tape / outer-measure laws.
- finite_optimal_error / twirledLaw_TV_exact / carry_exact_mean_TV: finite same-order support and TV statements.

In SameOrderBox.Crossed:
- forward_relation and paired: actual local labeled decision trees, unique bijection of consistent full outcomes; distinct-use enforced on every valid branch.
- perfect_dvd_product and finite_crossed_mean_TV_lower: exact finite arbitrary-order denominator obstruction and mean actual TV lower bound.

In SameOrderBox.BodorThreePR:
- trialCount_formula, actual_trial_mass: exact eight-history table and actual probability law.
- exact_after_repeat, almostSure_repeat, expected_distinct_PR: exact repeated law, total eventual success, and expected distinct-resource count.

The printed axiom dependencies of the reported principal theorems contain only the usual Lean logical axioms (propext, Classical.choice, Quot.sound), and no unproved premises are used for the finite or common-order claims. The additional analytic measurable whole-output variant, the expected consecutive-round interpolation, and the worst-input twirl are mathematical extensions, not additional mechanically checked endpoints in this package.

## Provenance

The seven-page math-first proof is in manuscript/paper.pdf with its TeX source. The prior mathematical note is preserved, with its historical verification status marked. The earlier sealed twelve-module package is same-order-boxes-FULL-STRICT-20261204.tar.gz, SHA-256 89ed87fb9ee12c1597288d3ab6a5830ff9c1b94e707c36e2a0db911f973da9d8. Its twelve Lean source files are unchanged. The original ResourceTree.lean is exactly the same author-project source as in the separate finite nonlocality result, SHA-256 25ac3533ca0a45beb22204d6b55d8b3dbb742d476092c94c9c78c6ca63ede6db. The three new proof modules are independently source-audited and strictly replayed with the complete dependency closure. All cited literature is credited, not bundled as unlicensed third-party source.

INDEPENDENT-RAW-AUDIT.md records the prior internal independent common-order model audit. INDEPENDENT-CROSSED-AUDIT.md records the independent review of the new three actual modules. No external peer review, priority certification, publication, or registry filing is implied by this internal exact replay.
