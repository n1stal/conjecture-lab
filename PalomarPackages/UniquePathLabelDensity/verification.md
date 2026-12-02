# Verification

* Lean 4.36.0, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842. All transitive package revisions pinned by lake-manifest.json.
* The standalone Challenge and Solution are separate Lean modules using only public Mathlib imports. Neither depends on the other or on a local model module.
* Fresh source replay in the initially empty v4 package succeeded with `-DwarningAsError=true`; see REPLAY.log. Challenge compiled separately with exactly the three expected open-theorem sorry warnings, see CHALLENGE.log.
* The selected theorems are `UniquePathLabel.not_popcount_upper`, `UniquePathLabel.cyclic_unbounded_gap`, and `UniquePathLabel.cyclic_linear_gap`; each depends only on propext, Classical.choice, Quot.sound. Every finite certificate uses Lean's kernel decision procedure. No native_decide, sorry, or extra axiom in Solution.
* Full elaborated model declarations and selected theorem types have identical pretty-printer output in separate imports; ASTChallenge.log and ASTSolution.log are byte-identical.
* Independent raw leanexport comparison also succeeds for all ten local declarations needed to match the Challenge's model and selected theorem types, including the generated recursive helper `walkLabels._f` and matcher `walkLabels.match_1`. RAW-EXPORT-PARITY.log records expression hashes, recursively hashed through the expression DAG with exact constant references and alpha-insensitive binder names. EXPORT-SHA256SUMS records both raw export hashes. This is a local exact model check, not an official hosted Palomar verdict.

To replay in the pinned Lean environment:

```sh
lake build Solution
lake build Challenge
lake env leanexport Challenge -- UniquePathLabel.not_popcount_upper UniquePathLabel.cyclic_unbounded_gap UniquePathLabel.cyclic_linear_gap > Challenge.ndjson
lake env leanexport Solution -- UniquePathLabel.not_popcount_upper UniquePathLabel.cyclic_unbounded_gap UniquePathLabel.cyclic_linear_gap > Solution.ndjson
python verify_export.py
```

The mathematical source audit, finite refutation, unbounded additive gap and stronger linear separation are described in PROOF.md and PRIOR_ART.md.
