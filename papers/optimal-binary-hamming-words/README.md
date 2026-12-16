# Optimal binary words with distinct pairwise Hamming distances

Jaime Nistal · [aiXiv:2612.05553](https://aixiv.online/abs/2612.05553) · [PDF](paper.pdf) · [LaTeX](paper.tex) · [complete source and verification bundle](https://aixiv.online/src/2612.05553v1)

The parity lower bound on the length of binary words with all pairwise Hamming distances distinct is attained for every order. The proof gives a deterministic construction. As a consequence, the complete graph on (n\ge2) vertices is Hamming-graceful exactly when (n) is a square or two more than a square, settling Shixin–Yu’s conjecture recorded by Gallian in 1998.

The paper credits the original parity obstruction and [ndesmo’s all-order question](https://github.com/ndesmo/leaning/issues/170), together with the earlier [eventual binary and universal ternary results](https://aixiv.online/abs/2612.05548).

Download and extract the [exact public source bundle](https://aixiv.online/src/2612.05553v1). It contains the released paper, `all.bin.xz`, `check.py` and `SHA256SUMS`. Run `sha256sum -c SHA256SUMS` and `python3 -B check.py --literal` in the extracted folder to verify the finite witnesses and integer budgets. The published bundle, not just this repository’s checker, is needed because it includes the witness data.

Three independent AI review rounds examined the proof across versions. The last checked the exact integrated deterministic release and finite certificates. These are not human peer review or formal verification.

- TeX SHA-256: `4f866ffb84ed2e0d5ef68e3633160422aacdefafa351d40fdef4a37646512c03`
- PDF SHA-256: `7c351d35c824cd656fe6291a8135f7c958a39eb836f004816c420acddd9de662`
- Checker SHA-256: `429d2e78f3c51d1c66cab1893a69b06086a48309755e69467aeb81b4a8cce44d`
- Complete source ZIP SHA-256: `d115587677a6833588fe64b84b3d7ab518240adcc05163e94d3843c904cc65b1`
- Witness file SHA-256: `0b73f732f16668a553c2f55d241233413d2750040933f5231cda8b215c4f94eb`
