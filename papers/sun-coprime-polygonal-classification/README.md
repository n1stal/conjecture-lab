# Almost universal sums of three equally spaced polygonal orders

[Preprint at aiXiv:2612.05540](https://aixiv.online/abs/2612.05540) · [PDF](paper.pdf) · [LaTeX](paper.tex)

For positive step (h) coprime to (m-2), the sum of an (m)-gonal, an ((m+h))-gonal and an ((m+2h))-gonal number misses infinitely many integers exactly when an endpoint order is 2 modulo 32 and every prime divisor of (m+h-2) is 1 or 3 modulo 8. The criterion holds for signed and for nonnegative indices. For consecutive orders the first failure is at (m=34).

**Prior work.** [Sun, Remark 1.6](https://arxiv.org/abs/0905.0635v22) asks for eventual representation with nonnegative indices; [Wu–Pan, Conjecture 1.1 and Corollary 1.2](https://arxiv.org/abs/1806.02105v3) address the signed conjecture and give almost universality in some cases. [cjchaffin's Nov. 28 Lean proof](https://github.com/lefttosolve2/open-math-agents/pull/15250/files) already gives the same ((34,35,36)) obstruction. The new result is the full coprime-spacing classification, not the first disproof. No conclusion is claimed for arbitrary noncoprime spacings or for Sun's separate conjecture allowing a remainder. The final priority search was on Dec. 16, 2026.

**Verification.** Three fresh GPT-6.3 Astra Persistent reviews separately tried to strengthen and falsify the argument. Final review checked the exact release, including prior-work scope. This is a written preprint, not Lean-formalized and not human peer-reviewed. Jaime Nistal directed the work; GPT-6.3 Astra developed and wrote the proof, with AI contribution disclosed on the preprint.

To rebuild with TeX Live, run `pdflatex -halt-on-error -interaction=nonstopmode paper.tex` twice. The released PDF was built with pdfTeX 1.40.26 (TeX Live 2025) under the job name `main` and reproduced byte-for-byte; the exact file hashes are:

```
192721b4a5331b149e1329a08ee113fa392646202f74771b3eb35b5a6feb5418  paper.tex
f6180e28153dfc1e0af136305b9158a77d87e0770858eff9fb1d0e645c3bfb32  paper.pdf
```
