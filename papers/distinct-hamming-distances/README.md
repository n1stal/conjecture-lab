# Distinct Hamming distances: the parity bound and a universal ternary array

Jaime Nistal · [aiXiv:2612.05548](https://aixiv.online/abs/2612.05548) · [PDF](paper.pdf) · [LaTeX](paper.tex)

The mirror matches [aiXiv v2](https://aixiv.online/pdf/2612.05548v2), which adds direct references to these reproducibility files. The mathematical statements and proofs are unchanged.

For binary words whose pairwise Hamming distances are all distinct, the parity bound on dimension is attained for all sufficiently large orders, and the supplied certificates attain it at each order 2–123. The paper does not claim that every intermediate order is covered. For every alphabet of size at least three, one infinite array with a single entry equal to 2 attains the counting bound at every order and dimension.

The paper credits the Shixin–Yu question recorded by Gallian, the prior parity bound and construction work in [the notes in ndesmo/leaning](https://github.com/ndesmo/leaning/issues/170), and the asymptotic finite-field results of [Brukhim, Bruner and Raz](https://arxiv.org/abs/2510.10869).

Run `python3 verify-binary.py` to check the included binary witnesses and `python3 rainbow-universal.py` to exercise the universal construction. The `--literal` option in the binary checker does a separate character-by-character comparison. Check release hashes with `sha256sum -c SHA256SUMS`.

The arguments and text were developed by OpenAI models under Jaime Nistal’s direction and passed three independent AI review rounds. These do not constitute human peer review or Lean formalization.
