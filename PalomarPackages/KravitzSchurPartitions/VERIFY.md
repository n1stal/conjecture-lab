# Verification

Lean 4.36.0, pinned Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
All seven exact mathematical source modules compile with warnings promoted
to errors. Selected theorem and both source-fidelity theorems use precisely
propext, Classical.choice, Quot.sound. The standalone Challenge contains
exactly one intentional theorem sorry.

Fresh source-only replay in a distinct workspace, using the same pinned
external Mathlib imports and no proof-workspace oleans: 7/7 strict PASS.
The source checksum manifest SHA256 is
6a3af7da1c58b19b34959379dc6ddede9e8d767cc63054446af8eba6acb8881a.

Raw declaration level/type/value audit of the model (including all recursively
referenced Kravitz model helpers) and the selected theorem type matched
byte-for-byte, after normalizing only diagnostic filenames.
Raw digest: aa46d165fbabd7f1cc94778ea0ebd77ce9e49ecdf97cc4b29b559b47a01b1e9c.
No hosted registry or human editorial verification claimed.
