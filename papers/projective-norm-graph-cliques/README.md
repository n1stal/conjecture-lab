# Sharp clique bounds and subgraph counts in projective norm graphs

[aiXiv:2612.05541](https://aixiv.online/abs/2612.05541) · [PDF](paper.pdf) · [LaTeX](paper.tex)

The paper proves a sharp upper bound of 2^(t−1)+1 on the clique number of projective norm graphs and classifies equality. It determines the clique number of NG(q,4) for every q and gives counterexamples to the published clique quasirandomness prediction and the earlier order-of-magnitude conjecture. These are not numbered Erdős problems.

**Original questions and prior work.** [The published Bayer–Mészáros–Rónyai–Szabó paper](https://doi.org/10.1017/fms.2026.10245) and its [2019 long version](https://arxiv.org/abs/1908.05190v1) use different quasirandomness predictions. The manuscript distinguishes them and does not contradict the fixed-graph results already proved there. It credits [Soto](https://doi.org/10.1007/978-3-032-27574-5_22) for binary norm-one codegrees, [Cassidy’s earlier local classification](https://github.com/eliottcassidy2000/math/blob/1e966d7467a3ea1e88d7c234567387285d7d4440/05-knowledge/results/binary_cubic_norm_neighborhood_spectrum_erdos_20261211.md), and [Kravatskiy’s unrestricted common-neighbor counts](https://github.com/alexlegeartis/MathNotSlop/tree/493f629be9e14970df7133ba3ef8f67dc293b819/results/graph-theory/projective-norm-graph-counts). The clique-conditioned results, global equality classification and displayed counterexamples are distinct. Priority was checked again Dec. 16, 2026.

**Verification.** Three fresh GPT-6.3 Astra Persistent reviews attacked the proof and sought stronger results. Independent implementations reproduced the 234 finite-field certificates, the two smallest odd-field clique enumerations, and the 62-by-62 determinant in Section 9. Jaime Nistal directed the work; GPT-6.3 Astra developed and wrote the argument. This is a written preprint, not Lean-formalized or human peer-reviewed.

To rebuild, run `pdflatex -halt-on-error -interaction=nonstopmode paper.tex` until references settle. The released PDF used the job name `main` and pdfTeX 1.40.26 (TeX Live 2025). The exact release hashes are:

```
65ebd2a36ef722f3c704cfb42c5fa41e7f70239afb4e4d3edb3be697d087df44  paper.tex
bd28190e03ba1a4b1d3a31d7778f4d29bb5d52929098bd3daf4c07d3b4619490  paper.pdf
```
