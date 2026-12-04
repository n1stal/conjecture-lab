# Karpas's 2017 first Kotlov generalization

This is the definitive strict and independently fresh-replayed source. The complete mathematical proof
in PROOF-AND-PROVENANCE.md has two independent internal audits. All six modules passed strict Lean verification and a fresh isolated replay.
The stronger second, facet-connectivity conjecture is not claimed.

The literal endpoint is
`KotlovOrientation.karpas_first_kotlov_generalization`.
It quantifies over actual Boolean vertices, deleted Finsets and every
k-coordinate subset, with ordinary graph connectivity in the surviving
induced cube. There are no abstract structural premises.

Exact toolchain: Lean 4.36.0; Mathlib revision
fc4f59e577feb1a4956671bc04ac18aaaf8cd842. check-group.py is a guarded serial
replay intended for use only when the shared compiler lane is explicitly
available. It binds accepted module outputs to exact source/dependency
hashes. It passed twice (staged and fresh).

Modules:
- KotlovCube: true cube flips, component closure and orientation equivalence.
- KotlovClifford: standard signed coordinate involutions, anticommutation
  and exact rational squared norm.
- KotlovWords: ordered subset words and literal signed specialization.
- KotlovConfinement: no-leakage norm argument and all suffixes.
- KotlovGeneric: univariate interpolation, explicit diagonal determinant
  minors and simultaneous rational choice.
- KotlovFinal: dimension-nullity and literal endpoint.

## Reproducibility

With the pinned Lean toolchain and Mathlib commit available, run:

    lake update
    lake exe cache get
    lake build

The strict checked build used the supplied lower-level serial runner:

    python check-group.py --all --out /path/to/new/empty/output \
      --lean /path/to/lean --packages .lake/packages

The runner checks the Lean version, Mathlib revision, exact dependency
object hashes, compiler warnings and final axiom reports. It pauses on
memory pressure. Both complete receipts and logs are in verification/.
They record identical six object hashes from staged and isolated replay.
The package distributes source, not compiled objects. The PDF is a
self-contained human-readable proof of the same theorem. It was rendered
offline with an existing TeX distribution and all four pages reviewed.
