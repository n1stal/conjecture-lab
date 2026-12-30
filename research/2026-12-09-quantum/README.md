# Mathematics and quantum science — 9 December 2026

**Jaime Nistal** · AI-assisted research with **OpenAI Codex**

This release contains 63 mathematical proof records. Each has at least two independent internal AI mathematical and original-statement audits; some records address several related questions, while others are explicit applications or strengthenings of known work. The count is **not** a count of original conjectures solved. None of these records is yet fully Lean-verified or externally peer reviewed. Priority and correctness remain provisional; prior results and dependencies are credited in each proof. This separate research-notebook collection does not alter the machine-verified catalogue or its counts.

## Current validation priorities

We are concentrating on four substantial claims, with an additional specialist-level review of proof, original scope and prior art. The following are candidates for polished manuscripts and external expert validation, not claims of peer-reviewed acceptance:

- [All-prime circulant quantum rigidity](prime-circulants-no-quantum-symmetry/PROOF.md): a uniform all-prime result, not bounded-order computation; four internal adversarial reviews passed, plus two further reviews of the [polished manuscript](prime-circulants-no-quantum-symmetry/MANUSCRIPT.md); native finite-field formalization under development.
- [Bipartite and finite hypergraph C*-algebra classification](bipartite-hypergraph-cstar-nuclearity/PROOF.md): nuclearity, exactness and the sharp representation dimension bound. [Polished manuscript](bipartite-hypergraph-cstar-nuclearity/MANUSCRIPT.md) and [structural appendix](bipartite-hypergraph-cstar-nuclearity/STRUCTURE.md) re-reviewed twice.
- [Double-comet spectral-gap conjecture](double-comet-tree-spectral-gap/PROOF.md): exact independent certificates for every order 2–199, separately replayed and reviewed; still relies on the October 2026 preprint for orders at least 200. [Polished manuscript](double-comet-tree-spectral-gap/MANUSCRIPT.md).
- [Harmonic DPP energy minimization](harmonic-dpp-all-riesz-energies/PROOF.md): all finite Riesz and log energies in the original invariant projection-kernel class, with extensions to two-point homogeneous spaces and Green energy. [Polished manuscript](harmonic-dpp-all-riesz-energies/MANUSCRIPT.md) gives a shorter discrete spectral-moment proof, independently re-reviewed twice.

All records below remain publicly available, including negative results and prior-art qualifications.

| Result | Main conclusion | Evidence |
| --- | --- | --- |
| [Polynomial-size unweighted perfect state transfer](polynomial-unweighted-perfect-transfer/PROOF.md) | Coutinho–Guo OP2.2: every positive transfer distance is realized at time π/2 with polynomially many vertices. | Mathematical proof; [exact construction verifier](polynomial-unweighted-perfect-transfer/verify.js) |
| [Irreducible nonquantum systems with reversible entangling interactions](irreducible-hybrid-interaction/PROOF.md) | Counterexample to the strengthened F12 irreducible-cone formulation; tensor-prime restrictions are not claimed. | Mathematical proof |
| [Infinitely many rank-two average-mixing graphs](rank-two-average-mixing/PROOF.md) | Coutinho–Guo published OP4.1 and Coutinho–Godsil 2021 Q18.6.1: explicit connected unweighted infinite family. | Mathematical proof; [exact Walsh verifier](rank-two-average-mixing/verify.py) |
| [Irregular graphs with global instantaneous uniform mixing](irregular-uniform-mixing/PROOF.md) | Godsil–Zhan Q6: infinite Cartesian-prime irregular family, first example on 64 vertices. | Mathematical proof |
| [Zero-coset Hamming quotient criterion and correction](hamming-quotient-uniform-mixing/PROOF.md) | Godsil–Zhan Q1 for q=2,3,4; printed Theorem 7(c) fails in both directions. | Mathematical proof and exact explicit witnesses |
| [Succinct polynomial-time cubelike PST](cubelike-pst-succinct-algorithm/PROOF.md) | Godsil's connection-set input problem: polynomial-time decision and exact displacement/time/certificate. | Mathematical proof; [executable Python](cubelike-pst-succinct-algorithm/cubelike_pst.py) |
| [Average-mixing rank of distance-regular graphs](distance-regular-average-mixing-rank/PROOF.md) | Coutinho–Guo published OP4.2: exact kernel formula for all diameter-positive distance-regular graphs, with primitive-case conventions made explicit. | Mathematical proof |
| [No perfect transfer across nonpendant bridges](no-perfect-transfer-across-bridges/PROOF.md) | Coutinho–Godsil–Juliano–van Bommel Problem 1: no transfer across a bridge with both components of size at least two. | Mathematical proof |

| [Quantum automorphisms of complete directed hypergraphs](complete-directed-hypergraph-quantum-automorphisms/PROOF.md) | Faross published Q6.1: the quantum automorphism group is the ordinary symmetric group, proper in the quantum symmetric group for n≥4. | Mathematical proof |
| [Non-tightness and improved bound for strongly cospectral cubelike sets](strongly-cospectral-cubelike-tightness/PROOF.md) | Árnadóttir–Godsil tightness is false: exact dimension-seven maximum four, plus analytic non-tightness for all odd dimensions ≥29 and improved asymptotic bound. | Mathematical proof; [exact finite certificate](strongly-cospectral-cubelike-tightness/certificate.py) |
| [Perfect transfer in line graphs of Cartesian products](cartesian-product-line-graph-transfer/PROOF.md) | Kim et al. Remark 8.7(c): among two connected nontrivial factors only C₄ admits line-graph adjacency PST. | Mathematical proof |

| [Complete pair-state transfer classification for distance-regular graphs](distance-regular-pair-state-transfer/PROOF.md) | Kim et al. §9 Q3 in the same-real-s setting: outside prior complete and cycle cases, only antipodal classes of sizes 2, 3, or 4 can transfer, with exact necessary-and-sufficient spectral tests. | Mathematical proof |

| [Asymptotic angular-energy maximization and sphere rigidity](mouchet-angular-energy/PROOF.md) | Mouchet's 2005 C∞: direct exact angular-deficit proof and near-maximizer empirical convergence (with earlier pair-energy implication for leading coefficient), after a similarity, to uniform sphere measure. Earlier physical conjecture dates to 1991. | Mathematical proof |

| [Six-point angular-energy maximum and octahedron uniqueness](mouchet-six-point-octahedron/PROOF.md) | Mouchet's 2005 C6: exact unrestricted maximum 12(1+√2), uniquely the regular octahedron up to similarity. | Mathematical proof |
| [Connected unsigned plus-to-minus pair-state transfer](plus-to-minus-pair-state-transfer/PROOF.md) | Kim et al. §9 Q1: explicit connected simple bipartite family with four distinct transfer vertices, starting at 56 vertices and time π/2. | Mathematical proof |

| [Five-point angular-energy maximum and triangular bipyramid uniqueness](mouchet-five-point-bipyramid/PROOF.md) | Mouchet's 2005 C5: exact unrestricted maximum, uniquely the specified triangular bipyramid up to similarity. | Mathematical proof |

| [Pair-state transfer classification in symmetric association schemes](symmetric-association-scheme-pair-transfer/PROOF.md) | Monterde–Pal §10: full same-real-s classification, including arbitrary positive relation-weighted and disconnected graphs, with exact phase and spectral criteria. | Mathematical proof |

| [Classical quantum symmetry for simple binary matroids](simple-binary-matroid-quantum-symmetry/PROOF.md) | Resolves the failed Fano computation in Corey et al.; all simple matroids with lines of size at most three have classical basis quantum symmetry, including Fano and all simple binary matroids. | Mathematical proof |
| [Sharp quartic spectral support in fractional revival](quartic-fractional-revival/PROOF.md) | Sharp degree-four field bound and an explicit connected 66-vertex unweighted graph with proper noncospectral fractional revival and quartic eigenvalues. | Mathematical proof |

| [Fractional random simplex and parallelepiped volumes](random-simplex-parallelepiped-volumes/PROOF.md) | Bilyk et al. 2023: the uniform sphere maximizes both volume moments for every 0<s<2 and the full stated dimension ranges, by Lorentzian polynomials. | Mathematical proof |

| [Balanced fractional revival between noncospectral vertices](balanced-noncospectral-fractional-revival/PROOF.md) | Godsil–Zhang published Q7.2: explicit connected simple unweighted graph with exactly balanced proper fractional revival between noncospectral vertices. | Mathematical proof |

| [Strongly sedentary cubic graph families cannot exist](strongly-sedentary-graph-families/PROOF.md) | Godsil's whole-graph near-one question: cubic families are impossible; in fact any such family must have quadratic edge density. | Mathematical proof |

| [Finite support of large-power simplex-volume maximizers](random-simplex-finite-support/PROOF.md) | Bilyk et al. 2023: every maximizing measure is finitely supported for s>2 throughout the stated simplex dimensions, extending the prior full-dimensional case. | Mathematical proof |

| [Only the cube has adjacency PST among connected cubic graphs](severini-cubic-perfect-state-transfer/PROOF.md) | Severini's 2010 unrestricted conjecture: a connected simple cubic graph admits perfect state transfer iff it is the 3-cube. | Mathematical proof |
| [No noncospectral fractional revival on trees](tree-noncospectral-fractional-revival/PROOF.md) | Godsil–Zhang published Q7.1: no proper adjacency fractional revival between noncospectral tree vertices; stronger bipartite unique-shortest-path obstruction. | Mathematical proof |

| [Complete-edge frame inequality for d+2 vertex polytopes](d-plus-two-polytope-edge-frame/PROOF.md) | Ledford–Rivera-Ayala–Schroeder Conj. 5.13: full intended all-dimensional inequality via Radon subdivision; printed dimensional typo disclosed. | Mathematical proof |

| [Disconnected uniform-minimization exponents for an equivalent sphere metric](disconnected-riesz-minimization-exponents/PROOF.md) | Grabner UP24 Q5.1: explicit metric equivalent to geodesic on S² with uniform minimization at 1/2 and 1 but not 3/4. | Mathematical proof |

| [Average-mixing rank is unbounded with tree order](tree-average-mixing-rank-finiteness/PROOF.md) | Godsil–Guo–Sinkovic 2018 Conj. 7.1: finitely many trees of rank ≤k; explicit bound n≤k(1+k·2^k) via algebraic elimination. | Mathematical proof |

| [Quantum rigidity of the Johnson graphs](johnson-graph-quantum-rigidity/PROOF.md) | Schmidt's 2020 general Johnson graph question: all nontrivial Johnson graphs are classical except J(4,2), including the unresolved J(6,3) case. | Mathematical proof; [exact symbolic contraction checker](johnson-graph-quantum-rigidity/wheel-checker.js) |
| [Sharp spherical volume of cyclic d-polytopes with d+3 vertices](cyclic-polytope-d-plus-three-volume/PROOF.md) | Horváth–Lángi 2014: exact unique within-cyclic maximum and strict exclusion of cyclic global maximizers for even d≥4. The 30 December correction withdraws the proposed unrestricted classification as a proved consequence. | Mathematical proof |

| [Quantum rigidity of the Tutte 12-cage](tutte-12-cage-quantum-rigidity/PROOF.md) | Schmidt's 2020 explicit open case: actual cage quantum automorphisms are classical, by a planar rooted tensor and character-table argument. | Mathematical proof; [exact checker](tutte-12-cage-quantum-rigidity/verify.js) |
| [Finite-support phase transition for spherical causal action](spherical-causal-action-finite-support/PROOF.md) | Finster–Schiefeneder 2013 Conj. 2.1–2.2: finite minimizing measure exists for every τ≥1, and every minimizer is finitely supported for τ>√2. | Mathematical proof |

| [Quantum rigidity of both uncolored 24-vertex magic-square graphs](magic-square-graph-quantum-rigidity/PROOF.md) | Schmidt 2020 and Weber 2023 Problem 3.8: both actual uncolored quantum-isomorphic magic-square graphs have classical quantum automorphism groups of ordinary order 1152. | Mathematical proof |

| [Commuting partial magic matrices cannot require quantum completion](commuting-partial-magic-matrix-completion/PROOF.md) | Weber 2023 Problem 3.6: any finite partial commuting pattern admitting quantum completion admits a commuting completion in the generated algebra. | Mathematical proof |

| [Quantum subgraph completion can fail](quantum-subgraph-completion-counterexample/PROOF.md) | Weber 2023 Problem 3.7: explicit 29-vertex marked graph admits a quantum K₆ injection but no quantum-isomorphic graph has a K₆. | Mathematical proof |

| [Constructive angular factorization of the Atiyah–Sutcliffe determinant](atiyah-sutcliffe-angular-factorization/PROOF.md) | Malkoun 2019 intended complex angular expansion for all n, and exact four-point formula including the corrected imaginary coefficient. Prior literal real-coefficient refutation credited. | Mathematical proof; [exact integer tally](atiyah-sutcliffe-angular-factorization/fourpoint-checker.js) |

| [Analytic four- and five-point hemisphere distance inequalities](hemisphere-distance-sums-four-five/PROOF.md) | Exact global square/pentagon maxima and uniqueness without computation; n=4 known, possible earlier n=5 computational proof not verified. | Independent mathematical proof |

| [Non-axisymmetric global minimizers for a smooth Onsager-type kernel](nonaxisymmetric-onsager-general-kernel/PROOF.md) | Ball's general-kernel question: explicit smooth even kernel with non-axisymmetric global minimizers at positive temperature; not the specific classical Onsager kernel. | Mathematical proof |

| [A magic isometry that cannot be completed even after C*-embedding](noncompletable-magic-isometry/PROOF.md) | Weber 2023 P3.3, Schäfer P1.4 and the 2012 question: explicit 4×6 projection array in M₃ with no magic completion in any unital extension. | Mathematical proof |
| [Faithfulness of the concrete S₄⁺ triple-R model](faithful-triple-r-quantum-permutation-model/PROOF.md) | Jung–Weber and Faroß–Weber: the actual triple-product representation is faithful in full C*-norm, extending the prior degree-50 computation to all degrees. | Mathematical proof; [exact Pauli checker](faithful-triple-r-quantum-permutation-model/pauli-checker.js) |

| [Classical Onsager dihedral critical points](classical-onsager-dihedral-critical-points/PROOF.md) | Yin–Zhang–Zhang (2022) Conj. 3.5: all prismatic orders; two independent proofs, with equal polygon concentration for all sufficiently large coupling. Secondary oblate branch connectivity remains open. | Mathematical proof |

| [Exact simplex shadow-covering optimum](simplex-shadow-covering-exact-optimum/PROOF.md) | Refutes Chen (2012) Conj. 1 and Chen–Khovanova–Klain (2014) sharp interpolation prediction in every n≥3; determines the exact fixed-simplex ratio in every dimension, with equality. General arbitrary-covering-body bound remains open. | Mathematical proof |

| [Bipartite and hypergraph C*-algebra nuclearity](bipartite-hypergraph-cstar-nuclearity/PROOF.md) | Schäfer Problem 1.2 and Schäfer–Weber Problem 8.1: nuclear iff K₂,₃-free in bipartite case; sharp dimension bound, complete finite directed hypergraph classification via published reduction. | Mathematical proof |

| [Two-projection complementary decomposition](weber-two-projection-decomposition/PROOF.md) | Weber (2023) P3.5: exact classification on arbitrary Hilbert space and von Neumann algebras, finite-rank feasibility and topology. Standard polar decomposition and Halmos credited. | Mathematical proof |

| [Determinant-constrained projective simplex](projective-simplex-fixed-determinant/PROOF.md) | Fincher–Olney–Cherry (2015) Conj. 12: all dimensions and determinant values, sharp optimum and equality; geometric application of Aliyev's 2024 scalar minimization. | Mathematical proof |

| [Quantum fractional automorphisms need not be polytopal](quantum-fractional-automorphism-nonpolytope/PROOF.md) | Baptista–Coutinho–Godsil–Schmidt (2026), Q1 and Q3: 48-vertex and 216-vertex ordinary connected counterexamples with exposed disk image; QI does not preserve polytopality. Also proves pseudo quantum compactness invariant without regularity. | Mathematical proof |

| [Polar fixed obstruction for bipartite unitaries](polar-fixed-obstruction-bipartite-unitaries/PROOF.md) | Benoist–Nechita (2017) specified one-step obstruction, explicit every local dimension ≥3, and higher-dimensional realignment fixed points. Distinct from almost-sure convergence. | Mathematical proof |

| [Hyperideal tetrahedron volume conjectures](hyperideal-tetrahedron-volume-conjectures/PROOF.md) | Frigerio–Moraschini (2019) Conj. 3, 4.1, 4.2 refuted by the same compact tetrahedron family, with exact large-edge volume gain and orbit-hull exclusion. Known small-edge theorem unchanged. [Sharp asymptotic and eventual unique optimizer](hyperideal-tetrahedron-volume-conjectures/ASYMPTOTIC-AND-MAXIMIZER.md). | Mathematical proof |

| [Banica-type hypergraph quantum automorphism group](banica-hypergraph-natural-quantum-action/PROOF.md) | Faroß (2026) Q6.3: intrinsic quantum group for all finite directed hypergraphs, natural C*-algebra action, exact Banica graph reduction and classical automorphisms. | Mathematical proof |

| [Double-comet tree spectral gap](double-comet-tree-spectral-gap/PROOF.md) | Completes Jovović–Koledin–Stanić (2018) Conj. 2.1: every order 2–199 by independent exact certificates, completing the proof with Cai–Chen–Zhang preprint n≥200. | Mathematical proof + reproducible certificate |
| [Harmonic DPP all Riesz energies](harmonic-dpp-all-riesz-energies/PROOF.md) | Beltrán–Marzo–Ortega-Cerdà (2016) Conj. 1, all admissible ranks, spherical dimensions and finite Riesz/log energies; extended-real comparison for all s≥0. | Mathematical proof |

| [Vector-valued Maclaurin inequalities](vector-valued-maclaurin-inequalities/PROOF.md) | Brazitikos–McIntyre (2021/22) Conj. 1, all dimensions, vector counts and exponents p∈[0,∞], corrected exact equality cases. Prior entropy contraction credited. | Mathematical proof |

| [Quantum-isomorphism invariance of four-point hyperbolicity](quantum-isomorphism-four-point-hyperbolicity/PROOF.md) | Freslon–Meunier–Pournajafi (2025) exact question; all six-distance pattern counts invariant, direct tensor proof and consequence of prior planar hom-count theorem. | Mathematical proof |
| [Finite quantum-Frucht with every prescribed classical group](finite-quantum-frucht-with-classical-group/PROOF.md) | Van Dobben de Bruyn–Roberson–Schmidt (2025) exact finite-dimensional question: connected graph realizes fixed perfect finite dual factor times any finite classical Γ. General tensor graph gadget; also all alternating solution groups and sharp PSL₂ perfectness threshold. | Mathematical proof |

| [Two sharp zonotope extremal questions](zonotope-circumradius-and-intrinsic-volume/PROOF.md) | Joós–Lángi (2023) P1 and P3: exact parity-dependent minimum circumradius equality classification and unique intrinsic-volume maximizer at fixed width for all k. | Mathematical proof |

| [Cocommutativity of graph quantum groups is undecidable](cocommutativity-graph-quantum-groups-undecidable/PROOF.md) | Van Dobben de Bruyn–Slofstra (2026) exact open question: RE-complete even for connected finite graphs, with stronger finite-representation promise. | Mathematical proof |

| [Projective free hyperoctahedral permutation obstruction](projective-hyperoctahedral-no-quantum-permutation/PROOF.md) | Gromada (2023) Q5.13: all n≥2 excluded by circle quantum subgroup; rank one trivial. | Mathematical proof |
| [Sekine quantum permutation groups](sekine-quantum-permutation-groups/PROOF.md) | Banica–McCarthy (2022) finite-set question: all Sekine parameters, faithful action on 4k points. Also rules out full ordinary graph realization for all nontrivial Sekine groups. | Mathematical proof |

| [All-prime circulant quantum rigidity](prime-circulants-no-quantum-symmetry/PROOF.md) | Resolves Chassaniol (2019) larger prime-type question and Marashdeh (2026) Conj. 9.1, 9.3 and Q9.5: all noncomplete/nonempty vertex-transitive prime-order graphs are quantum rigid; full two-basepoint matrix algebra. | Mathematical proof (four independent internal AI audits) |

| [Hyperbolic stress characteristic polynomial disproof](hyperbolic-stress-characteristic-polynomial-disproof/PROOF.md) | Lizhao Zhang (2007/2018) Conj. 3.6 and 3.8 refuted by exact H³ five-point geometry, with reproducible rational certificate for a negative cubic discriminant; also kernel Conj. 2.27/2.28 refuted. | Mathematical proof + reproducible certificate |

| [Equifacetal simplex centers](edmonds-equifacetal-simplex-centers/PROOF.md) | Edmonds (2004/2009): Version 1 follows from Kuchment (1972), credited; explicit finite-list Version 2 proof, explicit 11D and 31D Version 3 counterexamples, and distinct single-center obstruction for genuine simplices. [Polished manuscript](edmonds-equifacetal-simplex-centers/MANUSCRIPT.md). | Mathematical proof |

| [Six-point planar MST ratio counterexample](six-point-planar-mst-ratio-disproof/PROOF.md) | Dumitrescu–Pach–Tóth (2023/2025), exact arXiv Conj. 1 refuted with six integer planar points and all 31 bipartitions certified; no n≥7 claim. | Mathematical proof + reproducible certificate |

| [Kac–Paljutkin and H₂⁺ graph actions](kac-paljutkin-free-hyperoctahedral-graph-actions/PROOF.md) | Banica–McCarthy (2022): every graph with faithful Kac–Paljutkin action admits faithful H₂⁺ action, with a complete criterion for lifting the specified embedding. | Mathematical proof + reproducible certificate |

## Exact reproducibility

The construction and arithmetic scripts use only standard Node.js or Python, without numerical matrix exponentiation. Their finite checks corroborate the general proofs rather than replace them. All 63 results still require native formal verification; uncompiled Lean source drafts are not included in this release.

Existing [Lean-verified research archive](../../results-index.md) and citations are unchanged.
