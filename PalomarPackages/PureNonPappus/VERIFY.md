# Verification receipt — fixed-width upgrade

- Lean 4.36.0, Mathlib pin `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (included lake manifest).
- Complete fresh strict source-only replay of all **53** modules in `BUILD_ORDER.txt`, with warnings treated as errors: all passed. Seven new modules implement the uniform fixed-width strengthening; the earlier 46 source modules remain unchanged.
- The selected original theorems `PureMulti.alfarano_degen_open_question_a` and `PureMulti.alfarano_degen_open_question_b`, and the strengthened theorem `PureMulti.alfarano_degen_uniform_width_168`, depend solely on `propext`, `Classical.choice`, and `Quot.sound`.
- Standalone `Challenge.lean` imports only Mathlib and contains exactly three intended statement placeholders. There are no proof placeholders or custom axioms in the solution source closure.
- Independent raw elaborated declaration comparison: all relevant source model definitions, the rank structure and fields, and three selected theorem types were exactly equal (1,349,415 bytes each after normalizing source-position prefixes); SHA-256 `66efc44ff4ff7559f7d71114b18edd8fa988477d7cc93e307f41d1f17d27659a`.
- Exact source manifest SHA-256 `4f84652b3d83ed2fa9b26845df17b9e92dd3cab72c72d58755641df589651895`; source-only replay log SHA-256 `b617ee6fc5e0a8c55f8a795f6a5c4fcded127c36957339cc9e448ccd7f3fe77c`; standalone Challenge SHA-256 `4417eb8727951b6127f109f7014b719365625e4de0b8447446f57950610117d4`.
- The seven new modules use stock Mathlib's exact finite field extension and Schwartz–Zippel theorems, integer polynomial certificate bounds, and no external solver or numerical assumption. The width 168 is sufficient for every finite field; no minimality claim is made.
- This is a local strict source replay and declaration parity receipt, not hosted Palomar acceptance or human peer review.
