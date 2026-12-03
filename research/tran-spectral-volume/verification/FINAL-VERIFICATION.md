# Final strict verification and scope record
3 December 2026 UTC.

**Fresh complete source-only replay: PASS, 98/98 local Lean modules.**
This includes 28 new Volume-prefixed modules and 70 exact inherited
local modules (with source provenance and applicable upstream license).
No project compiled objects were reused. All modules were rebuilt
serially in a new temporary workspace with Lean 4.36.0, pinned Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842 and its pinned dependency cache,
one worker, warnings as errors. All 124 displayed axiom reports list
only propext, Classical.choice and Quot.sound. Replay process exit 0;
log has no errors or warnings; source manifest matched every byte.
No proof placeholders, custom axioms, unsafe or native_decide in source.

The exact public endpoint in lean/VolumeFull.lean is
AbsoluteVolume.full_uniform_spectral_volume_limits. It states all three
literal full unordered normalized uniform spectral volume limits for every
fixed m≥2 as n tends to infinity. It uses physical complex unitary orbits,
actual separability and PPT, and the prior exact CAS spectral ratio. The
endpoint is not an equality of these sets at fixed finite dimensions.
The ordered/full equivalence and exact CAS ratio are independently
printed, as are deterministic gap and probability/affine intermediates.

Exact artifact digests:
- VolumeFull.lean: 01e479b0d717240a1758273569ebc88c6c1aa36032fadff13b4815039b75de9d
- full-replay.log: c4b75fac35432318bb07cdc0d9422bddeed1b0c0e28ddcfedda64df4a5b853f7
- paper/paper.tex: 7375d2c28f26c526dc2efa01d864921b9ddda1493daeb31cb6386d3cfd00f913
- paper/paper.pdf: 8be32c7c4aa706fa3b04a2c65402d19e017eabd72908f08ff36aa1b0358b331c
- INDEPENDENT-SPIN-VOLUME-AUDIT-20261203.md:
  a8488813cdbae06a9b4ad2b2e68db74d2f059ec7fcffb41a80752df969993714
- INDEPENDENT-SPIN-FINAL-SCOPE-AUDIT-20261203.md:
  f0dfa94b4c831df3c6db3fa150625f1893a63c234186fbf4b15c44dd28007da9

Both independent AI-assisted mathematical/source audits found no gap.
The final paper has six pages, compiled cleanly and all six pages were
visually inspected. The final scope audit reviewed the exact theorem and
paper source hashes above. No human peer review has been obtained.

This is the verified source-and-paper research package, not yet a
Palomar Challenge/Solution structural port or hosted comparator preflight.
