# Local verification receipt

Full clean source replay, 2 December 2026. Lean 4.36.0 and Mathlib
revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

All 17 Lean modules compiled in dependency order. All source files are
module-style, with public imports and exposed public declarations.
The only sorry is the independent Challenge theorem body; all selected
solution terms use no nonstandard axiom, sorry, admit or native_decide.

```
'Oboudi.gal_question_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'Oboudi.global_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
'Oboudi.domination_odd_gal_trivial' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Separate Lean processes imported Challenge and Solution and printed
raw levels, types and values of Dom, decidableDom, domSets, d and D,
and raw levels and type of gal_question_four. Removing diagnostic
filename/position prefixes only yielded byte-identical results
(46,401 bytes each).

Raw AST SHA-256:
`dfb86ca983c9e24897e5ffe53323cef9ec9a346fa759722214ec17a222d9578f`.

Every one of the 13 shared Oboudi supporting modules is byte-identical
to the first Oboudi package. Two additional checked modules prove global
factorization and the Galois argument. This result is the unconditional
negative answer to Question 4 of arXiv:2611.37797v1, not merely a
formalization of the source's conditional Corollary 5.4.

Local mechanical verification; no human peer review or Palomar
registration is claimed.
