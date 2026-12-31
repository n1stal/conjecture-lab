# Mathematical research notes

Read the [illustrated catalogue](https://conjectures.nist.al/catalogue/) or open a manuscript below. Each article has editable LaTeX and a compiled PDF. The catalogue pairs the argument with its sources, AI disclosure and verification record where available.

The PDFs are research manuscripts, not claims of human peer review. The [citable catalogue](../results-index.md) remains the authoritative list of formal verification and registry statuses. Historical proof links are preserved.

| Research note | Read | Source | Formal proof and status |
| --- | --- | --- | --- |
| An infinite family of counterexamples to Turau's amnesiac flooding conjecture | [PDF](amnesiac-flooding/paper.pdf) | [LaTeX](amnesiac-flooding/paper.tex) | [Catalogue](../catalogue/amnesiac-flooding.md) |
| Sharp lower bounds on the moduli of conjugates of Pisot numbers | [PDF](hare-sidorov-pisot/paper.pdf) | [LaTeX](hare-sidorov-pisot/paper.tex) · [certificate script](hare-sidorov-pisot/verify_certificates.py) | [Catalogue](../catalogue/hare-sidorov-pisot.md) |
| The degree-zero subalgebra of the one-sided Witt enveloping algebra is not Noetherian | [PDF](witt-euler-centralizer/paper.pdf) | [LaTeX](witt-euler-centralizer/paper.tex) | [Catalogue](../catalogue/witt-euler-centralizer.md) |
| A uniform one-sided bound for 4A−A and bounded stability of 4-sum-free sets | [PDF](hegarty-ognissanti-dilates/paper.pdf) | [LaTeX](hegarty-ognissanti-dilates/paper.tex) | [Catalogue](../catalogue/hegarty-ognissanti-dilates.md) |
| The sharp fractional vertex-arboricity bound for bipartite planar graphs | [PDF](fractional-planar-arboricity-sharp/paper.pdf) | [LaTeX](fractional-planar-arboricity-sharp/paper.tex) | [Catalogue](../catalogue/fractional-planar-arboricity-sharp.md) |
| Polynomial amortized exact quantum-state mass production without extra qubits | [PDF](quantum-mass-production/paper.pdf) | [LaTeX](quantum-mass-production/paper.tex) | [Catalogue](../catalogue/quantum-mass-production.md) |
| Song–Chen Conjectures 12 and 13: extremal negativity and antisymmetric rigidity | [PDF](song-chen-witness-rigidity/paper.pdf) | [LaTeX](song-chen-witness-rigidity/paper.tex) | [Catalogue](../catalogue/song-chen-witness-rigidity.md) |
| Two questions of Simonovits and T. Sós on arithmetic-progression intersections | [PDF](simonovits-sos-arithmetic-intersections/paper.pdf) | [LaTeX](simonovits-sos-arithmetic-intersections/paper.tex) | [Catalogue](../catalogue/simonovits-sos-arithmetic-intersections.md) |
| Extremal families with prescribed graph intersections | [PDF](simonovits-sos-graph-intersections/paper.pdf) | [LaTeX](simonovits-sos-graph-intersections/paper.tex) | [Catalogue](../catalogue/simonovits-sos-graph-intersections.md) |

To rebuild an article with a standard TeX Live installation:

```sh
cd papers/amnesiac-flooding
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

- [Outcome-equality Bell facet counterexample](outcome-equality-bell-facet/paper.pdf) · [LaTeX](outcome-equality-bell-facet/paper.tex) · [full immutable proof](https://github.com/n1stal/conjecture-lab/blob/daf2b180970173e11e36ebd1ae2feb3169833804/PalomarPackages/OutcomeEquality/PROOF.md).

- [Closest positive-partial-transpose entanglement to the maximally mixed state](ppt-ball-contact/paper.pdf) · [LaTeX](ppt-ball-contact/paper.tex) · [57-module verification and scope](../research/ppt-ball-contact-complete/README.md). Both local dimensions at least three; the qubit–qudit case and absolute-PPT conjecture remain open.

- [A universal abundance bound of 0.38318 for union-closed families](frankl-union-closed/paper.pdf) · [LaTeX](frankl-union-closed/paper.tex) · [Exact Lean certificate and replay instructions](../research/frankl-bound-38318/README.md). The full Frankl conjecture (1/2) is open; local strict Lean and independent endpoint/archive audit, not registered or peer reviewed.

- [A purity ball of absolute Schmidt number two](schmidt-two-purity-ball/paper.pdf) · [LaTeX](schmidt-two-purity-ball/paper.tex) · [Strict Lean source and verification](../research/schmidt-two-purity-ball/README.md). All finite bipartite dimensions; purity at most 1/(D−2) guarantees absolute Schmidt number at most two. A sufficient bound, not a sharpness claim.

- [A universal purity ball for absolute Schmidt number k (version 2)](schmidt-k-purity-ball/paper.pdf) · [LaTeX](schmidt-k-purity-ball/paper.tex) · [Full exact source and replay](../research/schmidt-k-purity-ball-v2/README.md). Extends the preceding k=2 paper to every k≥1, with no sharpness claim. The [original k=2 version](schmidt-two-purity-ball/paper.pdf) remains available.

- [An entanglement-breaking Pauli channel producing magic](eb-pauli-magic/paper.pdf) · [LaTeX](eb-pauli-magic/paper.tex) · [Full Lean proof and verification](../research/eb-pauli-magic/README.md).

- [Strict dimension-uniform purity balls (v3)](schmidt-k-strict-purity-ball/paper.pdf) · [LaTeX](schmidt-k-strict-purity-ball/paper.tex) · [Exact pinned proof and appendix](../research/schmidt-k-strict-purity-ball/README.md).

- [Gisin’s 2007 single-PR-box simulation question](gisin-one-pr-box/paper.pdf) · [LaTeX](gisin-one-pr-box/paper.tex) · [Exact source and verification](../catalogue/gisin-one-pr-box.md). Locally Lean-verified; not registered or peer reviewed.

- [Exact adaptive PPT-preserving-assisted capacity of general Platypus channels](platypus-ppt-capacity/paper.pdf) · [LaTeX](platypus-ppt-capacity/paper.tex) · [Exact source and verification](../catalogue/platypus-ppt-capacity.md). Locally Lean-verified; not registered or peer reviewed.

- [Sharp quantum nonlocality measurement-setting cutoff](quantum-setting-sharpness/paper.pdf) · [LaTeX](quantum-setting-sharpness/paper.tex) · [Exact source and verification](../catalogue/quantum-setting-sharpness.md). Locally Lean-verified; not registered or peer reviewed.

- [The critical weight of separating union-closed families](falgas-ravry-critical-weight/paper.pdf) · [LaTeX](falgas-ravry-critical-weight/paper.tex) · [Exact source and verification](../catalogue/falgas-ravry-critical-weight.md). Locally Lean-verified; not registered or peer reviewed.

- [Clarisse Conjecture II.2: optimal Schmidt witnesses](clarisse-ii2-all-ranks/paper.pdf) · [LaTeX](clarisse-ii2-all-ranks/paper.tex) · [Exact source and verification](../catalogue/clarisse-ii2-all-ranks.md). Locally Lean-verified; not registered or peer reviewed.

- [A universal abundance bound above 0.385000001 for union-closed families](frankl-bound-385/paper.pdf) · [LaTeX](frankl-bound-385/paper.tex) · [Exact Lean source, receipts and replay](../catalogue/frankl-bound-385.md). Staged end-to-end Lean verification with independent mathematical and source audit; not registered or peer reviewed. Earlier 0.38318 paper remains archived.

- [Primitive reciprocal sums: a counterexample to the 1967 summability theorem and a sharp correction](erdos-sarkozy-szemeredi-1967-summability-correction/paper.pdf) · [LaTeX](erdos-sarkozy-szemeredi-1967-summability-correction/paper.tex) · [Exact source and verification](../catalogue/erdos-sarkozy-szemeredi-1967-summability-correction.md). Isolated fresh Lean replay; not registered or peer reviewed.

- [Uniform convergence of the arithmetic means of a Lagrange interpolation process](erdos-1991-uniform-cesaro-convergence/paper.pdf) · [LaTeX](erdos-1991-uniform-cesaro-convergence/paper.tex) · [Exact source and verification](../catalogue/erdos-1991-uniform-cesaro-convergence.md). Isolated fresh Lean replay; not registered or peer reviewed.

- [The convergence set of signed arithmetic means of Chebyshev interpolation has full Hausdorff dimension](erdos-1991-fixed-chebyshev-dimension/paper.pdf) · [LaTeX](erdos-1991-fixed-chebyshev-dimension/paper.tex) · [Exact source and verification](../catalogue/erdos-1991-fixed-chebyshev-dimension.md). Isolated fresh Lean replay; not registered or peer reviewed.

- [The capacity-one conjecture for components of polynomial lemniscates](ghra-capacity-one/paper.pdf) · [LaTeX](ghra-capacity-one/paper.tex) · [Exact source and verification](../catalogue/ghra-capacity-one.md). Isolated fresh Lean replay; not registered or peer reviewed.

- [A capacity-only gap for polynomial lemniscate components does not exist](ehp-1958-capacity-only-gap/paper.pdf) · [LaTeX](ehp-1958-capacity-only-gap/paper.tex) · [Exact source and verification](../catalogue/ehp-1958-capacity-only-gap.md). Isolated fresh Lean replay; not registered or peer reviewed.

- [An exact variational law for the maximum number of components of polynomial lemniscates](ghra-all-compact-variational/paper.pdf) · [LaTeX](ghra-all-compact-variational/paper.tex) · [Exact source and verification](../catalogue/ghra-all-compact-variational.md). Isolated fresh Lean replay; not registered or peer reviewed.

- [An exact entropy law for the maximum number of lemniscate components in disks](ghra-disk-entropy/paper.pdf) · [LaTeX](ghra-disk-entropy/paper.tex) · [Exact source and verification](../catalogue/ghra-disk-entropy.md). Isolated fresh Lean replay; not registered or peer reviewed.

## Independently reviewed preprints (not Lean-formalized)

These [preprints](https://conjectures.nist.al/catalogue/?proof=preprint#entries) received independent AI review. Each release describes what the reviewers checked. Human peer review is a separate process.

- [The least eigenvalue of Shirazi's weighted perfect-matching matrix](shirazi-matching-spectrum/paper.pdf) · [LaTeX](shirazi-matching-spectrum/paper.tex) · [release and prior work](shirazi-matching-spectrum/README.md)

- [Fixed-parameter recognition of proper color-line graphs: an alternative exposition](proper-color-line-graphs/paper.pdf) · [LaTeX](proper-color-line-graphs/paper.tex) · [release and prior work](proper-color-line-graphs/README.md)

- [Exact complexity of recognizing maximal-independent-set cardinality spectra](maximal-independent-set-sizes/paper.pdf) · [LaTeX](maximal-independent-set-sizes/paper.tex) · [release and prior work](maximal-independent-set-sizes/README.md)

- [Monopolar recognition is NP-complete one vertex from bipartite graphs](monopolar-near-bipartite/paper.pdf) · [LaTeX](monopolar-near-bipartite/paper.tex) · [release and prior work](monopolar-near-bipartite/README.md)

- [Matching gap in XP and polynomial-time recognition of equimatchable sets](matching-gap-equimatchable/paper.pdf) · [LaTeX](matching-gap-equimatchable/paper.tex) · [release and prior work](matching-gap-equimatchable/README.md)

- [The complexity of recognizing bounded-degree dynamics at the unary and Boolean binary dependency bounds](bounded-degree-dynamics/paper.pdf) · [LaTeX](bounded-degree-dynamics/paper.tex) · [release and prior work](bounded-degree-dynamics/README.md)

- [Universal reachability of quantum Nim positions](quantum-nim-reachability/paper.pdf) · [LaTeX](quantum-nim-reachability/paper.tex) · [release and prior work](quantum-nim-reachability/README.md)

- [Approximation hardness of symmetric numerical matching at every fixed arity: an alternative proof](symmetric-numerical-matching/paper.pdf) · [LaTeX](symmetric-numerical-matching/paper.tex) · [release and prior work](symmetric-numerical-matching/README.md)

- [A Perfect Graph with Comparability Cover Number Two and Partition Number Three](perfect-graph-comparability-gap/paper.pdf) · [LaTeX](perfect-graph-comparability-gap/paper.tex) · [release and prior work](perfect-graph-comparability-gap/README.md)

- [Fixed-parameter tractability of three-machine flow-shop makespan](three-machine-flow-shop/paper.pdf) · [LaTeX](three-machine-flow-shop/paper.tex) · [release and prior work](three-machine-flow-shop/README.md)

- [A proof of the two-part edge-decomposition theorem for topological-minor-closed classes](two-part-edge-decomposition/paper.pdf) · [LaTeX](two-part-edge-decomposition/paper.tex) · [release and prior work](two-part-edge-decomposition/README.md)

- [The Linear Bound for One-Close Sperner Families over a Fixed Alphabet](one-close-sperner-families/paper.pdf) · [LaTeX](one-close-sperner-families/paper.tex) · [release and prior work](one-close-sperner-families/README.md)

- [Modular additive chromatic number is unbounded on connected bipartite graphs](modular-additive-chromatic-number/paper.pdf) · [LaTeX](modular-additive-chromatic-number/paper.tex) · [release and prior work](modular-additive-chromatic-number/README.md)

- [Quantum violation of all proper bipartite Bell facets opposite at most four binary measurements](four-binary-bell-facets/paper.pdf) · [LaTeX](four-binary-bell-facets/paper.tex) · [release and prior work](four-binary-bell-facets/README.md)

- [Deterministic Parity-Constrained Acyclic Orientations of Subcubic Graphs: An Alternative Exposition](subcubic-parity-orientations/paper.pdf) · [LaTeX](subcubic-parity-orientations/paper.tex) · [release and prior work](subcubic-parity-orientations/README.md)

- [Odd rings of Petersen negators refute the odd-order half of Chen–Shan’s Conjecture 1.2](odd-petersen-negator-rings/paper.pdf) · [LaTeX](odd-petersen-negator-rings/paper.tex) · [release and prior work](odd-petersen-negator-rings/README.md)

- [A Weighted Drisko Theorem for Bipartite Matchings](weighted-drisko-bipartite-matchings/paper.pdf) · [LaTeX](weighted-drisko-bipartite-matchings/paper.tex) · [release and prior work](weighted-drisko-bipartite-matchings/README.md)

- [Upper Clique Transversal is NP-complete on directed path graphs: an alternative exposition](upper-clique-transversal-directed-path/paper.pdf) · [LaTeX](upper-clique-transversal-directed-path/paper.tex) · [release and prior work](upper-clique-transversal-directed-path/README.md)

- [The weighted colorful Carathéodory question of Aharoni and Briggs has a linear obstruction](weighted-colorful-caratheodory-gap/paper.pdf) · [LaTeX](weighted-colorful-caratheodory-gap/paper.tex) · [release and prior work](weighted-colorful-caratheodory-gap/README.md)

- [Centrally symmetric polytopes with no locally anti-blocking realization](centrally-symmetric-non-lab-polytopes/paper.pdf) · [LaTeX](centrally-symmetric-non-lab-polytopes/paper.tex) · [release and prior work](centrally-symmetric-non-lab-polytopes/README.md)

- [Subgraph complementation to chordal graphs is NP-complete](chordal-subgraph-complementation/paper.pdf) · [LaTeX](chordal-subgraph-complementation/paper.tex) · [release and prior work](chordal-subgraph-complementation/README.md)
- [A strict integrality-gap improvement for weighted matchoids without projective planes](weighted-matchoid-gap/paper.pdf) · [LaTeX](weighted-matchoid-gap/paper.tex) · [release and prior work](weighted-matchoid-gap/README.md)
- [The Sharp Asymptotic Constant for the Union of Small Minimal Hitting Sets](minimal-hitting-set-union/paper.pdf) · [LaTeX](minimal-hitting-set-union/paper.tex) · [release and prior work](minimal-hitting-set-union/README.md)
- [An Alternative Asymptotic Proof for Unlabeled Compression of Pentagon Joins](pentagon-join-compression/paper.pdf) · [LaTeX](pentagon-join-compression/paper.tex) · [release and prior work](pentagon-join-compression/README.md)
- [Recognizing Last-In Branch Leaves of Breadth-First Search in Chordal Graphs](bfs-last-in-chordal-leaves/paper.pdf) · [LaTeX](bfs-last-in-chordal-leaves/paper.tex) · [release and prior work](bfs-last-in-chordal-leaves/README.md)
- [The sharp elegant Bell bound for a prescribed pure two-qubit state](elegant-bell-pure-qubits/paper.pdf) · [LaTeX](elegant-bell-pure-qubits/paper.tex) · [release and prior work](elegant-bell-pure-qubits/README.md)
- [A common vertex in optimal weighted path packings of P5-free graphs](weighted-p5-path-packings/paper.pdf) · [LaTeX](weighted-p5-path-packings/paper.tex) · [release and prior work](weighted-p5-path-packings/README.md)
- [All-size polynomial-depth dualities for seven commuting Pauli lattice Hamiltonians](seven-pauli-lattice-dualities/paper.pdf) · [LaTeX](seven-pauli-lattice-dualities/paper.tex) · [release and prior work](seven-pauli-lattice-dualities/README.md)
- [Optimal vertex-separating and identifying path systems are NP-complete: an alternative proof](optimal-separating-path-systems/paper.pdf) · [LaTeX](optimal-separating-path-systems/paper.tex) · [release and prior work](optimal-separating-path-systems/README.md)

- [The odd midpoint of the uniform witness problem and a sharp small-witness threshold](uniform-witness-midpoint/paper.pdf) · [LaTeX](uniform-witness-midpoint/paper.tex) · [release and prior work](uniform-witness-midpoint/README.md)
- [A Polynomial-Time Algorithm for Tree 3-Spanners of Chordal Graphs](chordal-tree-3-spanners/paper.pdf) · [LaTeX](chordal-tree-3-spanners/paper.tex) · [release and prior work](chordal-tree-3-spanners/README.md)

- [Perfect Graph Sandwich Is NP-complete](perfect-graph-sandwich/paper.pdf) · [LaTeX](perfect-graph-sandwich/paper.tex) · [release and prior work](perfect-graph-sandwich/README.md)
- [An Alternative Derivation of a Special Case of Fractional Covering Counterexamples](fractional-matroid-coloring/paper.pdf) · [LaTeX](fractional-matroid-coloring/paper.tex) · [release and prior work](fractional-matroid-coloring/README.md)
- [Optimal Expected Rates for Monotone Binary Learning](optimal-monotone-binary-learning/paper.pdf) · [LaTeX](optimal-monotone-binary-learning/paper.tex) · [release and prior work](optimal-monotone-binary-learning/README.md)
- [Hypergraphs of bounded disjointness: the Scott–Wilmer conjectures](scott-wilmer-bounded-disjointness/paper.pdf) · [LaTeX](scott-wilmer-bounded-disjointness/paper.tex) · [release and prior work](scott-wilmer-bounded-disjointness/README.md)
- [Proof of Kato–Kosuda–Tokushige’s stronger product inequality](kato-kosuda-tokushige-product/paper.pdf) · [LaTeX](kato-kosuda-tokushige-product/paper.tex) · [release and prior work](kato-kosuda-tokushige-product/README.md)
- [The Alon–Defant equality on irredundance in direct products: an alternative exposition](alon-defant-irredundance/paper.pdf) · [LaTeX](alon-defant-irredundance/paper.tex) · [release and prior work](alon-defant-irredundance/README.md)

- [Ordering the images of arbitrary linear forms on a common integer set](nathanson-ordering-linear-form-images/paper.pdf) · [LaTeX](nathanson-ordering-linear-form-images/paper.tex) · [release and prior work](nathanson-ordering-linear-form-images/README.md).
- [A hexagonal counterexample to the four-point relative-distance conjecture](langi-lassak-four-point/paper.pdf) · [LaTeX](langi-lassak-four-point/paper.tex) · [release and prior work](langi-lassak-four-point/README.md) · [aiXiv:2612.12713](https://aixiv.online/abs/2612.12713).
- [Trees with the same distinct positive eigenvalues and unbounded order ratios](csikvari-almost-integral-trees/paper.pdf) · [LaTeX](csikvari-almost-integral-trees/paper.tex) · [release and prior work](csikvari-almost-integral-trees/README.md).
- [Long runs of log-concavity failures in pure O-sequences](pure-o-sequence-type-three/paper.pdf) · [LaTeX](pure-o-sequence-type-three/paper.tex) · [release and prior work](pure-o-sequence-type-three/README.md).

- [Equal pair sums without a translate-doubling predecessor](chen-lev-equal-pair-sums/paper.pdf) · [LaTeX](chen-lev-equal-pair-sums/paper.tex) · [release and prior work](chen-lev-equal-pair-sums/README.md) · [aiXiv:2612.12711](https://aixiv.online/abs/2612.12711).
- [Density of acyclic roots on trivially perfect graphs: an alternative proof](acyclic-root-density/paper.pdf) · [LaTeX](acyclic-root-density/paper.tex) · [release and prior work](acyclic-root-density/README.md).
- [The symmetric core of a simplex does not maximize projection-body volume: further counterexamples](brannen-symmetric-core/paper.pdf) · [LaTeX](brannen-symmetric-core/paper.tex) · [release and prior work](brannen-symmetric-core/README.md).
- [The sharp asymptotic constant for vertex-weighted graph burning with a bounded additive error](vertex-weighted-burning-constant/paper.pdf) · [LaTeX](vertex-weighted-burning-constant/paper.tex) · [release and prior work](vertex-weighted-burning-constant/README.md).
- [A sharp, unattained volume bound for inscribed cyclic three-polytopes](cyclic-three/README.md) · **[30 December 2026 correction](cyclic-three/README.md):** the six-vertex priority citation is corrected; the paper’s proof and sharp bound stand. [Corrected PDF](https://conjectures.nist.al/papers/cyclic-three/paper.pdf?v=9297d201) · [repository copy](cyclic-three/paper.pdf) · [Corrected LaTeX](cyclic-three/paper.tex) · [first-edition PDF](https://github.com/n1stal/conjecture-lab/blob/d74a811176a2167991eab46828926e6d9fc73bcd/papers/cyclic-three/paper.pdf) · [Horváth–Lángi corrigendum](https://arxiv.org/abs/2612.43501).
- [Volume optimality of the regular trigonometric cyclic polytope](trigonometric/README.md) · **[30–31 December 2026 corrections](trigonometric/README.md):** the unrestricted value and equality classification were withdrawn on 30 December, and on 31 December prior credit was added to Blake Stone (26 December 2026) for the global d+3 and d+4 cyclic maxima, unconditional d+3 and D_n-symmetric Property Z rigidity, Property Z of P_* for all n ≥ d+3, and cyclic exclusion; unconditional (symmetry-free) Property Z rigidity at d+4 (Theorem 5) and simultaneous instability for n ≥ d+5 (Theorem 6 and Theorem 1) stand. [PDF](trigonometric/paper.pdf) · [LaTeX](trigonometric/paper.tex) · [first-edition PDF](https://github.com/n1stal/conjecture-lab/blob/d74a811176a2167991eab46828926e6d9fc73bcd/papers/trigonometric/paper.pdf) · [30 December edition](https://github.com/n1stal/conjecture-lab/tree/612ca82f70610fa0ed5466ed11c4f7d237d30a27/papers/trigonometric) · [Horváth–Lángi corrigendum](https://arxiv.org/abs/2612.43501).
- [The order of a uniform tree subgraph near the complete graph](near-complete/paper.pdf) · [LaTeX](near-complete/paper.tex) · [release and prior work](near-complete/README.md).
- [The diameter-three Wiener deficit](diameter-three-wiener-deficit/paper.pdf) · [LaTeX](diameter-three-wiener-deficit/paper.tex) · [companion proofs, release and prior work](diameter-three-wiener-deficit/README.md).

- [The fourth-root scale for maximal supplements](akl-q9/paper.pdf) · [LaTeX](akl-q9/paper.tex) · [release and prior work](akl-q9/README.md).
- [The maximizing supporting hyperplane for a regular simplex and its reflection](horvath-simplex/paper.pdf) · [LaTeX](horvath-simplex/paper.tex) · [release and prior work](horvath-simplex/README.md).
- [Short witnesses and exact recognition of West stack-sorting fertilities](west-fertility/paper.pdf) · [LaTeX](west-fertility/paper.tex) · [release and prior work](west-fertility/README.md).

- [The first truncated eigenvalue is determined by the circumradius](truncated-laplacian-circumradius/paper.pdf) · [LaTeX](truncated-laplacian-circumradius/paper.tex) · [release and prior work](truncated-laplacian-circumradius/README.md) · [aiXiv:2612.12290](https://aixiv.online/abs/2612.12290).
- [The sharp unitary bound for five pentagonal minors](unitary-five-pentagonal-minors/paper.pdf) · [LaTeX](unitary-five-pentagonal-minors/paper.tex) · [release and prior work](unitary-five-pentagonal-minors/README.md) · [aiXiv:2612.12292](https://aixiv.online/abs/2612.12292).
- [Two pieces do not suffice to mirror almost every tetrahedron](tetrahedron-mirror-three-pieces/paper.pdf) · [LaTeX](tetrahedron-mirror-three-pieces/paper.tex) · [release and prior work](tetrahedron-mirror-three-pieces/README.md).
- [Rooted-copy domination does not control heat traces](lyons-rooted-heat/paper.pdf) · [LaTeX](lyons-rooted-heat/paper.tex) · [release and prior work](lyons-rooted-heat/README.md) · [aiXiv:2612.12297](https://aixiv.online/abs/2612.12297).
- [Ellipsoids refute Błocki’s complex isoperimetric conjecture](blocki-levi/paper.pdf) · [LaTeX](blocki-levi/paper.tex) · [release and prior work](blocki-levi/README.md) · [aiXiv:2612.12296](https://aixiv.online/abs/2612.12296).
- [The exact simplex–diamond dilation scales](passer-simplex-diamond/paper.pdf) · [LaTeX](passer-simplex-diamond/paper.tex) · [release and prior work](passer-simplex-diamond/README.md).
- [The circle minimizes the planar Euclidean photon-number integral](planar-photon-number/paper.pdf) · [LaTeX](planar-photon-number/paper.tex) · [release and prior work](planar-photon-number/README.md).
- [A counterexample to the Cameron–Mol edge-addition conjecture](cameron-mol-refutation/paper.pdf) · [LaTeX](cameron-mol-refutation/paper.tex) · [release and prior work](cameron-mol-refutation/README.md).
- [An exact 6,000-vertex comparison for the permutation Tutte product](csikvari-permutation-tutte/paper.pdf) · [LaTeX](csikvari-permutation-tutte/paper.tex) · [release and prior work](csikvari-permutation-tutte/README.md).
- [Recognizing lattice-path flag diagrams: an alternative exposition](lattice-path-flag-diagrams/paper.pdf) · [LaTeX](lattice-path-flag-diagrams/paper.tex) · [release and prior work](lattice-path-flag-diagrams/README.md).
- [When can a Hopf map take chromatic symmetric functions to graph complements?](hopf-chromatic-complements/paper.pdf) · [LaTeX](hopf-chromatic-complements/paper.tex) · [release and prior work](hopf-chromatic-complements/README.md).
- [Large fragments at prescribed growth in unlabelled bridge-alterable graph classes](mcdiarmid-fragments-finite-growth/paper.pdf) · [LaTeX](mcdiarmid-fragments-finite-growth/paper.tex) · [release and prior work](mcdiarmid-fragments-finite-growth/README.md).
- [Hamiltonian bull-free chordal graphs are fully cycle extendable](bull-free-cycle-extension/paper.pdf) · [LaTeX](bull-free-cycle-extension/paper.tex) · [release and prior work](bull-free-cycle-extension/README.md).
- [The geometric Turán density of five-cycle crossing matchings](c5-crossing-matchings/paper.pdf) · [LaTeX](c5-crossing-matchings/paper.tex) · [release and prior work](c5-crossing-matchings/README.md).
- [Face nonrevisiting from two-dimensional faces](hersh-face-nonrevisiting/paper.pdf) · [LaTeX](hersh-face-nonrevisiting/paper.tex) · [release and prior work](hersh-face-nonrevisiting/README.md).
- [Crossings are unavoidable in order-type graphs](crossing-free-order-types/paper.pdf) · [LaTeX](crossing-free-order-types/paper.tex) · [release and prior work](crossing-free-order-types/README.md).
- [Treewidth and positive semidefinite forcing of Steiner triple incidence graphs: an alternative proof](steiner-incidence-treewidth/paper.pdf) · [LaTeX](steiner-incidence-treewidth/paper.tex) · [release and prior work](steiner-incidence-treewidth/README.md).
- [Vekua domains in every higher connectivity](vekua-higher-connectivity/paper.pdf) · [LaTeX](vekua-higher-connectivity/paper.tex) · [release and prior work](vekua-higher-connectivity/README.md).
- [A set of integers with both kinds of minimal additive complement and no co-minimal partner](no-cominimal-partner/paper.pdf) · [LaTeX](no-cominimal-partner/paper.tex) · [release and prior work](no-cominimal-partner/README.md).
- [A syndetic minimal additive complement robust under sparse edits](syndetic-complement/paper.pdf) · [LaTeX](syndetic-complement/paper.tex) · [release and prior work](syndetic-complement/README.md).
- [Diameter six is sharp for domination-root density in trees: an alternative proof](ordinary-domination-root-density/paper.pdf) · [LaTeX](ordinary-domination-root-density/paper.tex) · [release and prior work](ordinary-domination-root-density/README.md).
- [Transposition Gray codes for the union of two odd-order posets](two-odd-posets-gray-code/paper.pdf) · [LaTeX](two-odd-posets-gray-code/paper.tex) · [release and prior work](two-odd-posets-gray-code/README.md).
- [Quasi-flag face vectors need not be flag](quasi-flag-face-vectors/paper.pdf) · [LaTeX](quasi-flag-face-vectors/paper.tex) · [release and prior work](quasi-flag-face-vectors/README.md).

- [Nine-coin systems with nonorderly intermediate prefixes and the prefix patterns of ten-coin systems](vancott-zhang-nine-ten/paper.pdf) · [LaTeX](vancott-zhang-nine-ten/paper.tex) · [release and prior work](vancott-zhang-nine-ten/README.md).
- [Periodic symplectic billiards in Hexhouses and special octagons](symplectic-hexhouse-octagon/paper.pdf) · [LaTeX](symplectic-hexhouse-octagon/paper.tex) · [release and prior work](symplectic-hexhouse-octagon/README.md).
- [Derandomized sunflowers and a square-root lower bound for monotone real circuits](derandomized-sunflowers/paper.pdf) · [LaTeX](derandomized-sunflowers/paper.tex) · [scope and contemporaneous work by Karthik Sheshadri](derandomized-sunflowers/README.md).
- [Fermi acceleration with continuous wall velocity](fermi-acceleration-continuous-velocity/paper.pdf) · [LaTeX](fermi-acceleration-continuous-velocity/paper.tex) · [release and prior work](fermi-acceleration-continuous-velocity/README.md).
- [Periodic planar spectral gaps and the optimal cell size near the upper edge](periodic-planar-spectral-gaps/paper.pdf) · [LaTeX](periodic-planar-spectral-gaps/paper.tex) · [release and prior work](periodic-planar-spectral-gaps/README.md).
- [The first two extremal triangular tori and a sharp spectral band at sublinear genus](extremal-triangular-tori/paper.pdf) · [LaTeX](extremal-triangular-tori/paper.tex) · [release and prior work](extremal-triangular-tori/README.md).

- [Full-dimensional sets with no simply normal expansion in multinacci bases](baker-kong-multinacci-q2/paper.pdf) · [LaTeX](baker-kong-multinacci-q2/paper.tex) · [release and prior work](baker-kong-multinacci-q2/README.md) · [aiXiv:2612.07836](https://aixiv.online/abs/2612.07836). Answers Baker–Kong Q2 negatively; independent AI review, not Lean-formalized or human peer-reviewed.

- [Almost universal sums of three equally spaced polygonal orders](sun-coprime-polygonal-classification/paper.pdf) · [LaTeX](sun-coprime-polygonal-classification/paper.tex) · [release and prior work](sun-coprime-polygonal-classification/README.md) · [aiXiv:2612.05540](https://aixiv.online/abs/2612.05540).
- [Sharp clique bounds and subgraph counts in projective norm graphs](projective-norm-graph-cliques/paper.pdf) · [LaTeX](projective-norm-graph-cliques/paper.tex) · [release and prior work](projective-norm-graph-cliques/README.md) · [aiXiv:2612.05541](https://aixiv.online/abs/2612.05541).
- [A cylinder obstruction to Vaaler’s peakedness conjecture and sharp central sections in isotropic position](vaaler-peakedness-cylinder/paper.pdf) · [LaTeX](vaaler-peakedness-cylinder/paper.tex) · [release and prior work](vaaler-peakedness-cylinder/README.md) · [aiXiv:2612.05543](https://aixiv.online/abs/2612.05543).
- [A digit-sum obstruction to a critical base for simply normal expansions](baker-kong-critical-base/paper.pdf) · [LaTeX](baker-kong-critical-base/paper.tex) · [release and prior work](baker-kong-critical-base/README.md) · [aiXiv:2612.05544](https://aixiv.online/abs/2612.05544).
- [Intervals locally maximize Fourier moments at every real exponent above two](local-fourier-intervals/paper.pdf) · [LaTeX](local-fourier-intervals/paper.tex) · [release and prior work](local-fourier-intervals/README.md) · [aiXiv:2612.05545](https://aixiv.online/abs/2612.05545).
- [A unique best ellipsoid for every convex body](unique-best-ellipsoid/paper.pdf) · [LaTeX](unique-best-ellipsoid/paper.tex) · [release and prior work](unique-best-ellipsoid/README.md) · [aiXiv:2612.05547](https://aixiv.online/abs/2612.05547).
- [Distinct Hamming distances: the parity bound and a universal ternary array](distinct-hamming-distances/paper.pdf) · [LaTeX](distinct-hamming-distances/paper.tex) · [release and prior work](distinct-hamming-distances/README.md) · [aiXiv:2612.05548](https://aixiv.online/abs/2612.05548).
- [Escape for positively curved C² outer billiards](positive-curvature-outer-billiards/paper.pdf) · [LaTeX](positive-curvature-outer-billiards/paper.tex) · [release and prior work](positive-curvature-outer-billiards/README.md) · [aiXiv:2612.05549](https://aixiv.online/abs/2612.05549).
- [Exponentially many positive intersection maximizers and constant positive John volume](positive-intersection-maximizers/paper.pdf) · [LaTeX](positive-intersection-maximizers/paper.tex) · [release and prior work](positive-intersection-maximizers/README.md) · [aiXiv:2612.05551](https://aixiv.online/abs/2612.05551).
- [Exact product entropy for countable similarity systems with dependent codes](countable-similarity-products/paper.pdf) · [LaTeX](countable-similarity-products/paper.tex) · [release and prior work](countable-similarity-products/README.md) · [aiXiv:2612.05552](https://aixiv.online/abs/2612.05552).
- [Optimal binary words with distinct pairwise Hamming distances](optimal-binary-hamming-words/paper.pdf) · [LaTeX](optimal-binary-hamming-words/paper.tex) · [release and prior work](optimal-binary-hamming-words/README.md) · [aiXiv:2612.05553](https://aixiv.online/abs/2612.05553).
- [Escaping islands for the outer length billiard on a square](square-outer-length-escape/paper.pdf) · [LaTeX](square-outer-length-escape/paper.tex) · [release and prior work](square-outer-length-escape/README.md) · [aiXiv:2612.05554](https://aixiv.online/abs/2612.05554).
- [The maximum number of edges in critical graphs of chromatic number at least nine](erdos-917-critical-graphs/paper.pdf) · [LaTeX](erdos-917-critical-graphs/paper.tex) · [release and prior work](erdos-917-critical-graphs/README.md) · [aiXiv:2612.05555](https://aixiv.online/abs/2612.05555).
- [Escape rates and recurrence for outer symplectic billiards](outer-symplectic-growth/paper.pdf) · [LaTeX](outer-symplectic-growth/paper.tex) · [release and prior work](outer-symplectic-growth/README.md) · [aiXiv:2612.05933](https://aixiv.online/abs/2612.05933).
- [Elliptic islands for every circular cap](elliptic-islands-circular-caps/paper.pdf) · [LaTeX](elliptic-islands-circular-caps/paper.tex) · [release and prior work](elliptic-islands-circular-caps/README.md) · [aiXiv:2612.05935](https://aixiv.online/abs/2612.05935).
- [Prime avoidance in all-composite Fibonacci recurrences: height bounds for varying seeds](prime-avoidance-fibonacci/paper.pdf) · [LaTeX](prime-avoidance-fibonacci/paper.tex) · [release and prior work](prime-avoidance-fibonacci/README.md) · [aiXiv:2612.06067](https://aixiv.online/abs/2612.06067).
- [Escaping balls for circular caps](escaping-balls-circular-caps/paper.pdf) · [LaTeX](escaping-balls-circular-caps/paper.tex) · [release and prior work](escaping-balls-circular-caps/README.md) · [aiXiv:2612.06068](https://aixiv.online/abs/2612.06068).
- [Hyperbolic satellites of circular caps](hyperbolic-satellites-circular-caps/paper.pdf) · [LaTeX](hyperbolic-satellites-circular-caps/paper.tex) · [release and prior work](hyperbolic-satellites-circular-caps/README.md) · [aiXiv:2612.06069](https://aixiv.online/abs/2612.06069).
- [Only sides can sustain square-root escape in outer billiards](square-root-escape-outer-billiards/paper.pdf) · [LaTeX](square-root-escape-outer-billiards/paper.tex) · [release and prior work](square-root-escape-outer-billiards/README.md) · [aiXiv:2612.06070](https://aixiv.online/abs/2612.06070).
- [Escape and oscillation in a smooth outer billiard with one flat point](one-flat-outer-billiards/paper.pdf) · [LaTeX](one-flat-outer-billiards/paper.tex) · [release and prior work](one-flat-outer-billiards/README.md) · [aiXiv:2612.06071](https://aixiv.online/abs/2612.06071).
- [Infinite entropy in a smooth outer billiard with one flat point](infinite-entropy-outer-billiards/paper.pdf) · [LaTeX](infinite-entropy-outer-billiards/paper.tex) · [release and prior work](infinite-entropy-outer-billiards/README.md) · [aiXiv:2612.06081](https://aixiv.online/abs/2612.06081).
- [Infinite entropy with a single quadratic curvature zero](quadratic-zero-entropy/paper.pdf) · [LaTeX](quadratic-zero-entropy/paper.tex) · [release and prior work](quadratic-zero-entropy/README.md) · [aiXiv:2612.06083](https://aixiv.online/abs/2612.06083).
- [Ergodicity and Bernoulli returns in dispersing Fermi–Ulam models](fermi-ulam-bernoulli-returns/paper.pdf) · [LaTeX](fermi-ulam-bernoulli-returns/paper.tex) · [release and prior work](fermi-ulam-bernoulli-returns/README.md).
- [One chord-midpoint level characterizes inner product norms: an alternative proof](bmy-midpoint-rigidity/paper.pdf) · [LaTeX](bmy-midpoint-rigidity/paper.tex) · [scope, sources and review](bmy-midpoint-rigidity/README.md) · [aiXiv:2612.12715](https://aixiv.online/abs/2612.12715).
- [A corner cut creates a horseshoe in polygonal symplectic billiards](symplectic-corner-clipping/paper.pdf) · [LaTeX](symplectic-corner-clipping/paper.tex) · [scope, sources and review](symplectic-corner-clipping/README.md) · [aiXiv:2612.12716](https://aixiv.online/abs/2612.12716).
- [Strict Pólya bounds on square annuli of every thickness](square-annulus-polya/paper.pdf) · [LaTeX](square-annulus-polya/paper.tex) · [scope, sources and review](square-annulus-polya/README.md) · [aiXiv:2612.12718](https://aixiv.online/abs/2612.12718).
- [The maximum volume of an inscribed polytope with three excess vertices](spherical-d-plus-three-global/paper.pdf) · [LaTeX](spherical-d-plus-three-global/paper.tex) · [scope, sources and review](spherical-d-plus-three-global/README.md) · [aiXiv:2612.12720](https://aixiv.online/abs/2612.12720).
- [Sharp stability of section-cone data for symmetric convex bodies](bp5-sharp-stability/paper.pdf) · [LaTeX](bp5-sharp-stability/paper.tex) · [scope, sources and review](bp5-sharp-stability/README.md).
- [Shortest symplectic billiard periods on quadrilaterals](symplectic-quadrilateral-shortest-periods/paper.pdf) · [LaTeX](symplectic-quadrilateral-shortest-periods/paper.tex) · [scope, sources and review](symplectic-quadrilateral-shortest-periods/README.md).
- [All orbit periods of symplectic billiards in a golden quadrilateral](golden-quadrilateral-symplectic-periods/paper.pdf) · [LaTeX](golden-quadrilateral-symplectic-periods/paper.tex) · [scope, sources and review](golden-quadrilateral-symplectic-periods/README.md).
