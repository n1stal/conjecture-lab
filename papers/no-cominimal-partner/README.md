# A set of integers with both kinds of minimal additive complement and no co-minimal partner

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS) · [aiXiv:2701.00040](https://aixiv.online/abs/2701.00040)

**Result.** An eventually periodic set is a minimal additive complement to some set and has a minimal complement, yet has no co-minimal partner.

**Original question.** [Burcroff–Luntzlara, §6 Question 3](https://arxiv.org/abs/2006.12481).

**Prior work and scope.** The existence portions use mechanisms already captured by Kiss–Sándor–Yang. The separation is the nonexistence of a co-minimal partner. The [open-maths-results repository of T. Coates](https://github.com/Theo7c/open-maths-results/blob/84eea03a096241f6649d6528b96f2bbc47321b3b/problems/minimal-complement-no-co-minimal-pair/README.md) answered Question 3 one day earlier, on 28 December 2026, with a set unbounded in both directions. It left open whether an eventually periodic set can have the property. The example here is eventually periodic. The dated bibliography and comparisons in the manuscript delimit the claim; no assertion of absolute priority is made.

**Review and reproducibility.** Independent AI review checked the completed mathematical argument and its scope. Jaime Nistal directed the work; AI assisted with proof development, drafting and review. This preprint is not human peer-reviewed or Lean-formalized. On 31 December 2026 Claude Code added the credit to the work above and rebuilt the PDF. The theorem and its proof are unchanged. An independent AI reader then compared the new credits with the cited sources, and we corrected the errors it found. The [previous edition](https://github.com/n1stal/conjecture-lab/tree/952d9f2dd66339675d3fd61f993eb0f433c37b0b/papers/no-cominimal-partner) is kept.

The PDF was rebuilt with Tectonic 0.17.0:

```sh
SOURCE_DATE_EPOCH=1798718400 tectonic --untrusted --outdir build paper.tex
```
