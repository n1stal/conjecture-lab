# Convex position in the plane: ellipses for every sample size and triangles for all sufficiently large samples

Jaime Nistal · Research preprint · First published 15 December 2026 · Revised 1 January 2027

[Read the paper](paper.pdf) · [LaTeX source](paper.tex) · [Integer certificate](checks/certificate.py) · [Expected output](checks/expected.txt) · [Checksums](SHA256SUMS) · [aiXiv:2612.05103](https://aixiv.online/abs/2612.05103)

**Result.** Ellipses uniquely maximize the probability that all n independent uniform points in a planar convex body are vertices of their convex hull, for every n ≥ 4. Triangles uniquely minimize that probability for 4 through 8 points and for all sufficiently large samples. A uniform exponential estimate gives the large-sample result even for bodies approaching triangles. The paper does not give a lower bound for every intermediate sample size or an explicit threshold.

**Original question.** See [Marckert’s planar formulation](https://arxiv.org/abs/1511.03658), [Marckert and Rahmani on five points](https://doi.org/10.1112/mtk.12110) and [Marckert and Morin, §1.1 and Conjecture 1.8](https://arxiv.org/abs/2411.08456v2). The planar sample size varies. The fixed-floor problem adds two prescribed vertices to the random sample.

**Priority correction · 1 January 2027.** The [first edition](https://aixiv.online/pdf/2612.05103v1) overlooked the 19 November 2026 proofs of the six-point [triangle minimum](https://github.com/mxym/math/blob/59c823212883e1b26bfda23c34627a1d718d0c0b/research/sylvester-six-point-triangle-minimum/LOWER.md) and [ellipse maximum](https://github.com/mxym/math/blob/0ed6d05ed12c34f2adc11ceaa9aa0802c89b9b85/research/sylvester-six-point-ellipse-maximum/UPPER.md) in mxym/math. [Yongxian Zhang](https://doi.org/10.5281/zenodo.24366228) had already proved the fixed-floor minimum and refuted the square upper bound in the strip for every n ≥ 3. Section 7 gives alternative arguments and discusses the distinct contributions of He, Vázquez Velasco, blakestone-x/math and Fang. No priority claim is made for those comparisons.

**Related proofs.** The [Kiwi collection](https://doi.org/10.5281/zenodo.25844374) includes Adrián Vázquez Velasco’s proof of the ellipse maximum for all sample sizes from four onward (S0004) and his proofs of the triangle minimum for six through eight points (S1380). Its source history dates those files to 17 December 2026. The 15 December edition here already included these comparisons and the uniform large-sample estimate.

**Proof.** A mixed-volume formula for two complementary convex chains yields the upper comparison. The lower estimates use affine perimeter and a four-direction bound for the large-sample case. For small samples the proof of shaking monotonicity includes a finite polynomial calculation.

**Reproduction.** The source ZIP for the [original edition](https://aixiv.online/abs/2612.05103v1) includes the first checker. This edition adds an output file, rejects optimized runs and checks the published totals. Use Python 3.10 or later with the standard library. Run these commands from this directory.

```sh
shasum -a 256 -c SHA256SUMS
python3 -I -B checks/certificate.py > actual.txt
diff -u checks/expected.txt actual.txt
SOURCE_DATE_EPOCH=1798761600 tectonic --untrusted paper.tex
```

**Review and limits.** AI systems contributed to developing the proof, drafting the paper and checking it under Jaime Nistal’s research direction. An independent AI reader checked all four principal theorems, the proof reductions and the cited comparisons. A separate AI review of the certificate reproduced every coefficient across 607 comparisons by a separate permutation enumeration. These computations address the finite sign test in Section 6. The geometric reduction and the asymptotic arguments require mathematical review in their own right. This preprint has had no human peer review or formal verification. OpenAI Codex contributed as AI co-author to the revision, source checks and reproducibility work.
