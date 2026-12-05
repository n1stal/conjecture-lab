# Verification receipt

An isolated fresh replay checked 17 project modules and 1 pinned official Mathlib source module (18 targets). All targets replayed without warnings or errors. Every successful warm/fresh native object hash matched, and all 6 declared terminal results report only Lean's standard axioms `propext`, `Classical.choice`, and `Quot.sound`. Independent mathematical, semantic/source and two final raw-audit reviews passed; this is not external peer review.

- Sealed original complete fresh source-and-receipt archive SHA-256: `7bcdd7b9badb7acdd087655a6ade341c3184047fbcbc5ce45f27bd8b81e90718`.
- Fresh ledger SHA-256: `4a5aa86b2c88707a7eddab4fc34488a1ac550a07154d5bb6d76e7f144b74201d`.
- Checked final source SHA-256: `ac452011c499fec95db3662cd037ceca7d9389601c9c77593a29486805302f52`.
- Paper PDF SHA-256 (6 pages): `5df2a0088f80719c13379baeabe4baca0cb4f82fee4405b5f0ed6bb5c8393ae3`.
- Paper TeX SHA-256: `c7fd4a87b4c507dae4bbdbc42a6d8751753fae7ed7a31207ac61710ac3190b3b`.
- Independent final audit receipt hashes: `2b7ea913e48ff374edd82426d2d586e8ea71bd797e08cd3685dfaab44c4cddb0`, `0287a967b3948ddc81ee60f99dc3a7450c44269972d072a6beb233f1b61bf9ee`.

The public package retains source bytes, exact original fresh build records, raw compiler output for every target, module/source hashes, the axiom report, seal, pinned dependency revision manifest, and the replay environment. The original sealed archive also included internal coordination and audit provenance not needed to reproduce the result; the public package omits those and object caches. During release preparation, every archived file hash was checked against the original sealing manifest; all distributed proof files and raw receipts matched the original archive byte for byte.
