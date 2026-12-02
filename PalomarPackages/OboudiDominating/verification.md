# Local verification receipt

Verified 2 December 2026 with Lean 4.36.0, Mathlib revision
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

The independent Challenge and every one of the 14 solution modules
(compiled in dependency order) build successfully. Every Lean source uses
`module`, `public import`, and `@[expose] public section` for hosted
compatibility. The only admitted theorem is the expected challenge body.
No solution source contains sorry, admit, native_decide, or an axiom
declaration.

The selected theorem's axiom report:

```
'Oboudi.oboudi_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
```

All supporting selected proof modules report the same standard axioms.

Separate Lean processes imported Challenge and Solution and printed the
raw repr of levels and types of eight model definitions plus the selected
theorem, and the raw values of all eight definitions. After stripping only
the diagnostic filename/position prefix, both outputs were identical
byte-for-byte (72,782 bytes each).

SHA-256 of each normalized raw AST output:
`04a3a99872013708a5ea16c05d9d730a5ff9ba5db4ac26524cd3462b85a85049`.

The selected statement is the literal graph structure asserted in Oboudi's
Conjecture 1 (2016), repeated as Conjecture 5.2 in arXiv:2611.37797v1.
No numerical cutoff, connectedness, or unproved premise is used.
A separate bounded source audit located no prior resolution.
This receipt is local mechanical verification, not human peer review or a
claim of publication in the Palomar Registry.
