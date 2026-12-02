# Verification record (December 2, 2026)

- Toolchain: Lean 4.36.0; Mathlib git commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- Compiled **162** Lean modules, including two raw-expression probes. The project output directory initially contained no local compiled modules; its only other search paths were pinned external dependencies. Every proof module compiled with warnings treated as errors (a small fixed set of style-only linters was disabled). The separate challenge module contains the one intentional statement placeholder.
- Kernel axiom report for the selected theorem: `'DouaiProblem.sharp_douai_variance' depends on axioms: [propext, Classical.choice, Quot.sound]`. No solution sources contain substitute axioms, placeholders, or an external verification oracle.
- The standalone challenge and solution raw-expression dumps are byte-for-byte identical for seven mathematical definitions (types **and bodies**) and for the selected theorem type. SHA-256: `bc6c7bc47d926ff09b1a2e9351ecfb87a19f19cb84c547a849bc093652d1bf81` (123,359 bytes per dump).
- The public theorem quantifies over actual integral polytopes of **all** positive dimensions. The full solution supplies the actual count-generated polynomial, and the witness family is independently shown to satisfy the conventional definition. See [PROOF.md](PROOF.md) for what is—and is not—resolved. This record is from the authors’ build; it is not an external acceptance or review.
- `SHA256SUMS` records every file in this source distribution apart from itself. The bundled build manifests do not require a separate external source for the new mathematics.

See [README.md](README.md) for the reproduction commands. To verify the source hashes: `sha256sum -c SHA256SUMS`.
