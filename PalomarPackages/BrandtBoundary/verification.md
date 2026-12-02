# Local verification receipt

Checked 2026-12-02 using Lean 4.36.0 and Mathlib revision
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

Standalone compilation:

- Challenge.lean: compiled, only expected sorry warnings in the two
  challenge theorem bodies.
- BrandtBoundary.lean: compiled, no errors or sorry.
- BrandtFamily.lean: compiled, no errors or sorry.
- Solution.lean: compiled, no errors or sorry.

The selected theorem axiom reports were

```
'BrandtBoundary.brandt_thomasse_boundary_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrandtBoundary.all_multiples' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Separate Lean processes imported Challenge and Solution and printed
the raw `repr` of the types of `IsBlowup`, `FamilyVertices`,
`brandt_thomasse_boundary_false`, and `all_multiples`, plus the bodies of
the two definitions. Removing only the filename/position log prefixes,
the two 223,966-byte outputs compared byte-for-byte equal.

SHA-256 of each normalized output:
`8269c006ce10043c0979cd6904a1f2839ae1c0b418d63ae13b8912319d32e062`.

There are no problem-specific axioms, no native_decide, and no sorry
in any solution or supporting definition. Challenge has no local imports.
This receipt is local; it does not claim a Palomar public registration or
an independent human review.
