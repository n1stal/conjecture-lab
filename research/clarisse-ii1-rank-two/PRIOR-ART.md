# Primary-source and scope audit (3 December 2026)

## Original problem and exact current status

Lieven Clarisse, [Schmidt balls around the identity, arXiv:quant-ph/0512012v1](https://arxiv.org/abs/quant-ph/0512012v1), dated 1 December 2005, Conjecture II.1, printed p.5, Eq. (35)-(36), poses the dimension-uniform white-noise coefficient 4k²−2 for all square bipartite dimensions. The 2006 final journal article was published under the title [On the Schmidt robustness of pure states](https://doi.org/10.1088/0305-4470/39/16/010), J. Phys. A 39, 4239–4249. Its k=2 value is exactly 14. The present theorem proves that complete k=2 case and directly allows arbitrary unequal local dimensions.

A particularly relevant later primary source is Jofre Abellanet-Vidal, Guillem Müller-Rigat, Albert Rico and Anna Sanpera, [Bounding the entanglement of a state from its spectrum](https://arxiv.org/html/2604.02420v4), [Quantum 10, 2260 (6 November 2026)](https://doi.org/10.22331/q-2026-11-06-2260). Their Section 5.1 Conjecture 1 explicitly reuses the conjectured threshold and proposes conditions (26),(27) for arbitrary spectra. They report failed attempts to find either a proof or counterexample and experiments using as many as a million Haar-random global unitaries. Their Lemma 1 gives the underlying convex-hull implication. The present work proves both conditions for χ=2 by an explicit eigenprojector decomposition and quantifies over all actual global unitaries. The source's general χ≥3 conjecture remains outside our result.

The upper endpoint is not a new sharpness example by itself: the maximally entangled four-level obstruction was anticipated by Clarisse's original isotropic calculation, based on the Schmidt-number results of [Barbara M. Terhal and Paweł Horodecki, Phys. Rev. A 61, 040301 (2000)](https://arxiv.org/abs/quant-ph/9911117). The dimensionwise sharpness extension uses local isometric embedding/compression, which preserves Schmidt rank.

## Prior theorem credits and distinct work

- The positive k=1 white-noise threshold is the known pure-state random robustness theorem of [Guifré Vidal and Rolf Tarrach, Phys. Rev. A 59, 141–155 (1999)](https://arxiv.org/abs/quant-ph/9806094), cited as [13] by Clarisse. The negative interval [-1,0] follows from [Leonid Gurvits and Howard Barnum, Phys. Rev. A 66, 062311 (2002)](https://doi.org/10.1103/PhysRevA.66.062311); this is the known separable-ball proof input used in Lean.
- [Johnston, Li, Plosker, Poon and Regula, arXiv:1806.00653v3 (2018)](https://arxiv.org/abs/1806.00653v3) addresses standard and generalized robustness equalities for pure states, not the random white-noise quantity in Clarisse II.1.
- [Bharti, Gajjala and Haug, arXiv:2607.24479 (2026)](https://arxiv.org/abs/2607.24479) presents a separate two-copy Werner-state nondistillability result. Our explicit one-copy equality counterexample is not a claim about the multiple-copy problem or a new observation of the Werner boundary.
- The earlier Conjecture Lab PSD-relative Frobenius purity ball is a different direction-uniform ball problem, not the positive white-noise ray theorem proved here.

The bounded independent searches queried Clarisse's name, Conjecture II.1, the exact constant 14, random Schmidt robustness and the threshold -1/14. No earlier equivalent proof of the universal k=2 white-noise statement or both χ=2 spectral inequalities was identified. The explicit November 2026 re-conjecture is strong evidence that the old issue persisted; the absence of a search hit is not an exhaustive priority or human-review guarantee. No author contact or endorsement is claimed.

