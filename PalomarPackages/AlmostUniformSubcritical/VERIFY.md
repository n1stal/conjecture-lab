# Verification receipt
- Lean 4.36.0, pinned Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842; included pinned lake manifest.
- Fresh strict clean replay of all 39 modules; independent workspace separately replayed all 39 exact source modules. Only standard axioms.
- Selected theorems `PureMulti.alfarano_degen_open_question_c` and `PureMulti.au_subcritical_classification` depend on `propext`, `Classical.choice`, `Quot.sound` only.
- Standalone Challenge imports only Mathlib; two intended statement holes. No placeholders in solution.
- Raw model declarations and selected theorem types: exact normalized parity 1,030,442 bytes each, SHA-256 `76d97510aa55e84bb92734565d57cc6c310b36df44da29d78c8cdfcb4f1cb047`. Only source-position prefixes normalized.
- Independent standalone Challenge/raw audit additionally checks 19 declarations, exact SHA-256 `0631fb8437b6ea784b254702a553804d7da3d23f9a9e06df5b6b646bc74fa91b`. Challenge SHA-256 `c5626024e60015efda42b5e8da292f6351b41b55813bf66f218162f8d292c235`. Independent source manifest SHA-256 `9e11edf93b88aa4d1697fb8c1cc9d68389849c2c26618db17c4b90550079d9fd`.
- Local pinned proof checks and independent replay, not hosted Palomar acceptance or peer review.
