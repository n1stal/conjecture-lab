# An exact 6,000-vertex comparison for the permutation Tutte product

Jaime Nistal · 29 December 2026, revised 31 December 2026 · Combinatorics

[Revised paper](paper.pdf) · [LaTeX source](paper.tex) · [Original edition](https://github.com/n1stal/conjecture-lab/tree/cf3a1ecf10c6909b1455aba6a723483716ecaaa5/papers/csikvari-permutation-tutte) · [Checksums](SHA256SUMS)

**Credit correction, 31 December 2026.** [Zixuan He, 10 December 2026](https://worldresearchstate.com/research/papers/WRS-P006074/v/1/) had already disproved [Csikvári’s Conjecture 7.4](https://arxiv.org/abs/2502.19196v2). His §§2–3 give the two-maxima integral and exponential-peak method. [Li, Ge and Ma, §4, Lemma 4.1](https://arxiv.org/abs/2612.43643v1) credit He and establish general growth bounds for the same family. The first edition missed this work. We withdraw any implication of priority for the disproof, family or method.

**Result.** On 6,000 vertices, a partially leafed complete bipartite graph has a strictly smaller permutation Tutte axis product than the fully leafed graph. The exact ratio on one axis lies strictly between 0.99966 and 0.99967. This is a smaller certificate in a known family. No minimality claim is made. Neither the separate minimum-degree conjecture nor the ordinary Merino–Welsh conjecture is addressed.

**Reproduction.** Run `python3 verify.py` without optimization and compare with [the exact receipt](receipt.txt). The proof uses Csikvári’s integral representation and the earlier extremal comparison method. The numerical certificate and the general argument have different roles.

**Review and disclosure.** Independent AI review checked the corrected manuscript and the final prior-work attribution. An independent calculation confirmed the rational comparison and the proof for k ≥ 10⁹. The verifier reproduced the release receipt. The revised source has SHA-256 `f10d532f93c672527b7d40c2c7137b2126b1ee20a42711e1f621dd4673f6774a`. AI systems developed and drafted the work under the research direction of Jaime Nistal. Codex prepared the correction. This preprint has no human peer review or Lean formalization.

Build the PDF with `SOURCE_DATE_EPOCH=1798718400 tectonic --untrusted paper.tex` using Tectonic 0.17.0. The updated credits leave the theorems and proofs unchanged.
