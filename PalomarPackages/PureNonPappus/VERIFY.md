# Verification receipt

- Lean 4.36.0, Mathlib pin fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (included lake manifest).
- Fresh strict clean replay: all 46 source modules in BUILD_ORDER.txt, no warnings or errors. A second independent workspace replayed all 44 working modules and rebuilt all 10 affected modules of the frozen 46-module closure, yielding a matching exact-source manifest.
- Selected theorems `PureMulti.alfarano_degen_open_question_a` and `PureMulti.alfarano_degen_open_question_b` depend solely on `propext`, `Classical.choice`, `Quot.sound`.
- Standalone Challenge imports only Mathlib, and has exactly the two intended statement placeholders. All proof source files in the solution are free of placeholders.
- Independent raw elaborated expression comparison of all recursive model definitions and both selected theorem types: exactly equal 1,142,891 bytes each, SHA-256 `48115d33da0d00b9f9dcde0d63e44ad5b719029bc49e3904fd08b582ea588bc6`. Only source-position prefixes normalized.
- Independent exact-source manifest SHA-256: `1e544ceaa94929cb26ea329ef24b49f7a96bd30800f981bfc0e2f58c3d454077`. Frozen replay log SHA-256: `3a517a313a460040dcbd1f77fddbd73111b7696e450629803f42ca84f9815b27`.
- The polynomial certificate generator in tools/ is untrusted convenience code; Lean checks the actual coefficient identities. No external sparse algebra or floating point proof assumption.
- This is a local strict and independent replay and raw comparator parity check, not hosted Palomar acceptance or human peer review.
