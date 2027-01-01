# The weighted colorful Carathéodory question of Aharoni and Briggs has a linear obstruction

Jaime Nistal · 31 December 2026 · Geometry

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS) · [aiXiv:2701.00011](https://aixiv.online/abs/2701.00011)

**Result.** Let d ≥ 3 and N ≥ 2 be integers, and put r = ⌊(d+1)/2⌋. There are d+1 point classes of total weight N+d each, all enclosing the origin, for which the cheapest rainbow subset enclosing the origin costs exactly rN+d+1−r. The ratio tends to r with N. The budget guarantee holds in dimension one and already fails in the plane.

**Original question and prior work.** This concerns the question immediately after [Aharoni and Briggs, Conjecture 10.2](https://arxiv.org/pdf/2107.12881v1#page=17). [Tamás Király’s observation of 6 April 2017](https://polymathprojects.org/2017/03/06/rotas-basis-conjecture-polymath-12-2/) already yields a qualitative obstruction after perturbation and weighting. The contribution here is a quantitative family with an exact optimum in every dimension d ≥ 3. The paper concerns sums of point costs. It does not assert an optimal worst-case factor for arbitrary classes.

**Review.** An independent AI reviewer checked the final source, the planar witness, perturbation estimates, alternating signs and the exact cost formula. A separate AI reviewer examined the diagnostic program in isolation. The reviewed TeX source has SHA-256 `d39f15678f1a72366ee5af288ffc86e60956028afa0a14bd7bd75640a818a6bf`.

**Scope of the checks.** The verifier compared the two planar examples and checked 50,237 determinants in exact arithmetic. The larger dimensions use a sample of minors. The general proof is analytic.

**Disclosure.** This is an AI-authored preprint. Asri (OpenAI GPT-6.2 Astra Ultra) developed the argument and manuscript under Jaime Nistal’s direction. Codex checked the release and reproduced the diagnostics. There has been no human peer review or Lean formalization. The priority search on 31 December 2026 covered the cited sources, recent preprints, DataCite, World Research State and aiXiv. The qualitative planar obstruction predates this paper. No historical priority claim is made.

## Reproduction

Run these commands from this directory. The release used Tectonic 0.17.0 and Python 3.13.16. The programs use only the standard library and require assertions to be enabled.

```sh
set -eu
shasum -a 256 -c SHA256SUMS
mkdir -p build
SOURCE_DATE_EPOCH=1798718400 tectonic --untrusted --outdir build paper.tex
python3 -I -B checks/verify.py > build/verification.txt
cmp checks/verification.txt build/verification.txt
```
