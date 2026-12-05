# Fresh proof provenance

- Lean 4.36.0, Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- Isolated fresh replay: 16/16 successful modules (7 project, 9 pinned official); zero errors/warnings; 3 literal terminal axiom disclosures, each exactly propext, Classical.choice, Quot.sound.
- Original exact strict checkpoint SHA256: `539edb89f94ca9148cf5c66dd9314d32bc2fd8241c110b416bb1b7fc38058f3e`
- Exact fresh ledger SHA256: `5f60096f9ab56f1c0ed502ffd02c56f5774605174c31015f5778ae5b644d054c`
- Terminal source SHA256: `1c41e4110bb863c2a64d06889780c4d3ef23cc5e7742a8fff89a3a5d36c477fc`
- Terminal OLean SHA256 from actual fresh replay: `355408fe6b51375c290552044a1619b58425f86f4a0b1d4b7396a6a42a0739b0`
- All proof source, raw JSON receipts, full logs, ledger and recorded hash lists here are extracted byte-for-byte from the exact strict checkpoint. Public package omits private workspace and Library metadata. The only guard change is a portable serial lock pathname.
- Independent mathematical, literal source and final source-to-object provenance audits passed; no external peer review or priority certification asserted.

The public manifest verifies this distributed package, including the replay guard, source and evidence. It does not ship binary proof objects.
