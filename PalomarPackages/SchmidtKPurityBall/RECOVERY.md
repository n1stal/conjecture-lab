# Reproducibility receipt: version 3 source reconstruction

This is the regenerated, fully rechecked source distribution of the strict
dimension-uniform Schmidt-number radius theorem. It is not byte-identical
to the initially sealed version-3 archive. The mathematical scope and exact
five principal theorem signatures are unchanged.

The 92-module version-2 base was reconstructed from its preserved source
archive and recompiled with Lean 4.36.0 and Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The 65-module version-3
extension was rebuilt from 61 retained module sources and four reconstructed
dependency modules. SNkStrictGamma imports the already proved gamma root
and deletion results; the otherwise unused stronger auxiliary lemma is not
required by any endpoint. Every final source was strict-checked, including
the altered matrix Frobenius and finite-chart conditional proofs. The
complete 157-module closure and Solution wrapper pass using only propext,
Classical.choice and Quot.sound at each principal endpoint. Solution does
not import Challenge. The five intentional Challenge theorem placeholders
are its only uses of sorry; full printed endpoint types match exactly in
separate Challenge/Solution imports.

The mathematical paper has been regenerated from the exact proof structure.
The earlier independent mathematical audit applies to its underlying
finite-moment, relative-hole and clipping arguments. Neither that audit nor
kernel checking is human peer review. Earlier v2 verification artifacts
remain as historical provenance; the authoritative v3-check receipts are
the recovered-joined, recovered-solution, recovered-challenge and
recovered-type-diff files in verification. SHA256SUMS covers the complete
distributed files including the mathematical paper. The mathematical
theorem establishes a positive radius improvement, not the optimal radius.

Jaime Nistal, AI-assisted research and formalization (Codex).

