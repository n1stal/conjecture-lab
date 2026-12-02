# Verification

Lean 4.36.0, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

* Model: solution-side source model; exact grade/primitive/HRR literal predicates are independently duplicated in the standalone Challenge.
* Actual23: literal invariant quotient, exact ideal generators, explicit witness.
* SourceHRR: actual grading, exact primitive definition and full complex-HRR predicate.
* Socle23: nonzero concrete top element via an ideal-annihilating coefficient functional.
* GradeSpan: actual homogeneous quotient grades, top degree 6, direct counterexample.
* AG23: squarefree grade spans, one-dimensional top degree and genuine orientation.
* Pairing23: actual nondegenerate complementary multiplication pairings.
* HilbertObstruction: independent bounded-exponent Hilbert-product coefficient and rank proof; applying it to arbitrary A(m,n) relies on the source's established Eq. (1.2).
* Solution: comparator target theorem, unconditional.

The source files use only standard axioms propext, Classical.choice,
Quot.sound. The Challenge theorem alone contains the expected placeholder;
its definitions and relevant supporting lemmas contain none. Challenge imports only Mathlib, not any local module. The Solution does not import Challenge. Build logs are provided separately.

No claim of human review or registry acceptance is made.

## Local independent canonical comparison receipt (v2)

Each of the ten modules Challenge, Model, Actual23, SourceHRR,
Socle23, GradeSpan, AG23, Pairing23, HilbertObstruction and Solution
compiled in dependency order. Challenge imports only Mathlib;
it does not depend on the local Model file. Model independently
defines the solution source algebra and literal-model predicates.
The selected proof-independent model declarations and theorem
type contain zero compiler-generated local auxiliary proof
references. Proof-valued structural instances appearing in them
are explicitly named in both sources.

The target and orientation bridge axiom reports are:

    'AbdallahMcDaniel.source_HRR_implies_literal' depends on axioms: [propext, Classical.choice, Quot.sound]
    'AbdallahMcDaniel.complex_HRR_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]

The supplementary bridge proves that every genuine top-grade
orientation extends to the literal model and satisfies its full
odd/even complex-HRR conditions whenever it satisfies the original
source HRR definition. The formalization's target therefore refutes
every original source orientation.

The independent raw declaration probes report byte-for-byte
identical 7,597,107-byte outputs after removal of only diagnostic
filename prefixes. SHA-256 for each output:

    bd6a1f87efcf6cf1dddaabc80da9c5b6aef052beb455ee1d9de9dbde462421f1

No admitted theorem, axiom declaration, or native_decide occurs in
the solution sources. Challenge alone uses the expected theorem
placeholder. No registry acceptance or human review is claimed.
