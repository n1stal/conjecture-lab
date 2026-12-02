# Verification and source audit

- Original source: arXiv:2502.00799v1, Definitions 6.3 and 6.6, Conjecture 6.11. Checked current abstract version history (only v1) and HTML exact rules on 2026-12-02.
- Prior work: original Jackson–Tanigawa conjecture 2102.09901 Section 1 was refuted by Liwski–Mohammadi Example 6.5. New result addresses their refined criterion. Searches for the authors, conjecture number, refined valuation, counterexample, and erratum yielded no prior resolution. Related later Liwski–Mohammadi–Prébet arXiv:2504.16632v2/J. Algebra 691 (2026) addresses other maximal-degeneration problems, not this conjecture.
- Lean toolchain v4.36.0; Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
- All six solution modules compiled with Lean `-DwarningAsError=true`, in dependency order Model, Witness, Rank, Certificate, Valuation, Solution. No solution sorry, no native_decide.
- Selected theorem `LM.liwski_mohammadi_conjecture_6_11_false` axiom audit: [propext, Classical.choice, Quot.sound].
- Challenge compiled independently with only Mathlib imports and its intended theorem placeholder. The expanded output of `pp.all` for all publicly exposed model definitions and the selected theorem type was byte-identical for Challenge and Solution.
- Reproduce after `lake update` with `lake build Solution`; the intended Challenge contains a single placeholder, never imported into Solution.
- All model source definitions use exact integer arithmetic; the finite proper sequence minimum is directly characterized by attainment and comparison over every proper list, not by an unproved finite search cutoff. The explicit proof of initial stability makes all priority/selection issues moot.
