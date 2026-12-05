# Fresh proof provenance

- Lean 4.36.0, Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- Isolated fresh replay: 7/7 successful modules (7 project, 0 pinned official); zero errors/warnings; 6 literal terminal axiom disclosures, each exactly propext, Classical.choice, Quot.sound.
- Original exact strict checkpoint SHA256: `b4688cc09eab842bbe0e80ee9cf6e80c772e0fac90d15263de7899d24a53e894`.
- Exact fresh ledger SHA256: `e6ae619b365796fddd87e27fadaaf1680c64f95776e050c98c7d1abd61c343f3`.
- Terminal source SHA256: `bc3931b5fa5ac9a5b263965f2b40ce8b861fe7410f51f6a8b39dc52fa786c6d4`.
- Terminal OLean SHA256 from actual fresh replay: `ec93204dc1f0cad14b44fd0a1d0a1b22a6cb62cb8d6c3df04ca43d0588de9abe`.
- All proof source, raw JSON receipts, full logs, ledger and recorded hash lists here are extracted byte-for-byte from the exact strict checkpoint. Public package omits private workspace and Library metadata. The only guard change is a portable serial lock pathname.
- Independent mathematical, literal source and final source-to-object provenance audits passed; no external peer review or priority certification is asserted.

The public manifest verifies this distributed package, including the replay guard, source and evidence. It does not ship binary proof objects.
