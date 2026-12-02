# Source and priority audit (2026-12-02)

- Original: Dong, Ge, Gong, Ning, Ouyang, Tay, J. Graph Theory 96 (2021)
  343–360, DOI https://doi.org/10.1002/jgt.22617. Exact public preprint
  https://arxiv.org/pdf/1803.08658v3, Sec. 6, printed p. 17
  (zero-indexed PDF page 16), Conjectures 2 and 3. The upper comparison
  in C3 is with the complete graph of the same order; a proper chordal
  spanning subgraph exists for our graph (take the edgeless one).
- Yan Yang, https://arxiv.org/abs/2603.07510, Conj. 1.3 and
  https://arxiv.org/abs/2604.13221v2, Conj. 1.4, restate the all-orders
  negative-argument conjecture. The latter proves it only for
  x ≤ −3.01 Δ k, far from our negative rational input. These are
  partial results, not prior resolutions, and do not conflict.
- Known generalized theta polynomials and roots: Jason I. Brown and
  Carl A. Hickman, *On Chromatic Roots with Negative Real Part*, Ars
  Combinatoria 63 (2002), 211–221, sections 3–4,
  https://combinatorialpress.com/article/ars/Volume%20063/volume-63-paper-18.pdf,
  prove negative-real-part roots of equal-length three-path theta
  graphs for lengths at least 8. Alan D. Sokal, *Chromatic roots are
  dense in the whole complex plane*, Combin. Probab. Comput. 13
  (2004), 221–261, https://arxiv.org/abs/cond-mat/0012369, proves
  density using generalized theta graphs. These earlier roots are a
  conceptual obstruction to an all-orders sign claim (e.g. by
  analyzing Taylor singularities), and must not be confused with
  our explicit order-two sign reversal. Our contribution is the
  strict log-second-derivative counterexample, not the root theorem or
  generalized theta polynomial identity. We verified the latter
  independently by exact proper-color counting.
- Related positive-input midpoint inequalities are different:
  Zhang and Dong, https://arxiv.org/abs/2611.32465v1, and
  https://the-omega-institute.github.io/trureturing-mdbook/Library/TriangleFreeGraphs/zhangdong2026welsh.html
  (Dec 1) concern P_G(x)^2 ≥ P_G(x−1)P_G(x+1) in positive ranges.
  The latter explicitly mentions the negative-argument C2/3 only as
  related questions, not as its own results.
- Searches of the title, authors, exact higher-derivative assertion,
  negative argument log-concavity, theta graphs and reverse inequality,
  arXiv and AI math catalogues (MathDB, itsdavis, aiXiv, Hexagon,
  Trureturing) located no earlier explicit second-derivative disproof
  or proof of the same source statements. MathDB's matching
  "Dong–Ge–Gong–Ning–Ouyang–Tay higher-derivative conjecture for chromatic
  polynomials" entry listed open and zero solutions at the check.
  Historical search cannot establish exhaustive priority; cited
  earlier root and polynomial results remain essential credit.

Independent second mathematical audit: a separate worker expanded the
full degree-95 polynomial with exact rational arithmetic and obtained
the same strict curvature sign, re-read both original conjectures and
the above primary-source earlier results, and found no prior exact
second-order disproof. Exact source statements and proof boundaries
were checked before release.

Priority nuance: there is a short implication of the earlier root theorem
and classical Pringsheim's theorem that *some* derivative order violates
the all-orders conjecture. Choose a negative real x0 so a chromatic root
of negative real part is closer to x0 than 0 is. The Taylor series of
log((-1)^n P(x0)) minus log((-1)^n P(x0+h)) at h=0 would have nonnegative
coefficients if all the conjectured signs held, including the known
first-derivative sign. Its radius of convergence is the distance to the
nearest root, strictly smaller than -x0, because its derivative is a
logarithmic derivative with a pole at each root. Pringsheim then forces a
singularity at positive real h equal to that radius. Yet x0+h is still
negative, where the signed polynomial is positive and its logarithm
analytic. This contradiction explains why earlier root results already
obstruct the broad all-orders assertion, although we did not locate that
inference published as an answer to Dong et al. It does not specify the
violating order or show log-convexity at any point. The exact strict
second-order counterexample is a substantially stronger, direct result;
we do not infer novelty of the all-orders obstruction itself.
