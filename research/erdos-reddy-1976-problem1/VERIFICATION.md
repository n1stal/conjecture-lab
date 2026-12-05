# Verification receipt

An isolated fresh replay checked 9 project modules (9 targets). All targets replayed without warnings or errors. Every successful warm/fresh native object hash matched, and all 5 declared terminal results report only Lean's standard axioms `propext`, `Classical.choice`, and `Quot.sound`. Independent mathematical, semantic/source and two final raw-audit reviews passed; this is not external peer review.

- Sealed original complete fresh source-and-receipt archive SHA-256: `133d1a3a459204f7b915b91693d5de0e34fcd392bf162efc99b493f1679a0537`.
- Fresh ledger SHA-256: `62cc70f86f11e4ff0d08ad11b3f5e45dc773586544e6ba36bae48681ddd701ee`.
- Checked final source SHA-256: `7288fe9f7c66cc20873d69c2cd8aefe4d70d2c6b1b8cb0266501db6c1c8ea6eb`.
- Paper PDF SHA-256 (4 pages): `21a8625040f5340110f472a95741b58e51e7b98f40b4bdd6ba8bd50cf10486c7`.
- Paper TeX SHA-256: `773e4d602e10e7ffad435fffd58986bdf8234e361c7a1a4f00f0dcfc03e79b79`.
- Independent final audit receipt hashes: `88b4ad963c3dd6b64cc7e14c7875f39e8dab49b64abd8ac2518b1aed8a5b139f`, `70c6147526376ddf3d0508af71c74a0073b709204403861058d57acd1fd65beb`.

The public package retains source bytes, exact original fresh build records, raw compiler output for every target, module/source hashes, the axiom report, seal, pinned dependency revision manifest, and the replay environment. The original sealed archive also included internal coordination and audit provenance not needed to reproduce the result; the public package omits those and object caches. During release preparation, every archived file hash was checked against the original sealing manifest; all distributed proof files and raw receipts matched the original archive byte for byte.
