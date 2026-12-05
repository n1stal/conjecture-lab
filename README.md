# Conjecture Lab

Open mathematical research in discrete mathematics and quantum science. We pursue consequential open questions, with explicit mathematical proofs, prior-work checks and Lean 4 verification.

**Jaime Nistal** · AI research and formalization with **OpenAI Codex**

[Open research notebooks](research/README.md) · [Research papers](papers/README.md) · [Complete catalogue](results-index.md) · [Project page](https://nist.al/projects/conjecture-lab/) · [Citation guide](docs/provenance.md)

## Latest research milestone

**[A stronger universal Frankl bound](catalogue/frankl-bound-385.md):** every finite nontrivial union-closed family has an element of frequency strictly greater than 0.385000001; the universal infimum is at least that value, exceeding Peng's same-day announced 0.3845212599668. All 672 scalar blocks, 200 geometric pieces and the actual final theorem passed Lean with standard axioms. [Paper](papers/frankl-bound-385/paper.pdf) · [Exact source and replay](research/frankl-bound-385/README.md). Not a proof of the 1/2 conjecture or a peer-reviewed result.

**[Frankl’s union-closed families](research/frankl-union-closed.md):** every family has an element of frequency strictly greater than 0.38318; the universal infimum is at least 0.38318. The full 1/2 conjecture remains open. A same-day independent preprint by Xuyang Peng reports a stronger bound, 0.384521259966797796…, with [Lean source](https://github.com/Galuisss/frankl-verification); the earlier 0.38318 version was superseded; the stronger result above is linked separately. [Mathematical paper](papers/frankl-union-closed/paper.pdf) · [LaTeX](papers/frankl-union-closed/paper.tex) · [Strict Lean certificate and independent archive audit](research/frankl-bound-38318/README.md). Not registered or peer reviewed.

**[Universal absolute Schmidt-number purity ball (v2)](papers/schmidt-k-purity-ball/paper.pdf):** for every integer k≥1 and total dimension D>k, purity ≤1/(D−k) guarantees Schmidt number ≤k after all global unitaries. [Exact Lean certificate](research/schmidt-k-purity-ball-v2/README.md) · [Original k=2 version](papers/schmidt-two-purity-ball/paper.pdf). Independently mathematically audited; no sharpness, registration or peer-review claim.

**[Infinite Bell-facet family](research/bell-facet-violation.md):** for every k≥4, k+6 settings per party, L=k+1 and Q=NS=S=k+2. Formalized facets in both projected and ordinary local polytopes. [Proof](research/outcome-equality-infinite-family/README.md). Strengthens the original counterexample, whose immutable source is preserved.

**[Entanglement-breaking Pauli channels can produce magic](papers/eb-pauli-magic/paper.pdf):** an explicit seven-qubit counterexample to Kitzinger–Eisert–Kunjwal Conjecture 4, with a separable Choi state and non-stabilizer output. [Exact Lean proof and source audit](research/eb-pauli-magic/README.md). All 20 modules independently replayed; not registered or peer reviewed.

**[Strict dimension-uniform Schmidt-number purity balls (v3)](papers/schmidt-k-strict-purity-ball/paper.pdf):** for each k≥2 a positive epsilon_k independent of both dimensions improves the previous universal purity bound to 1/(D−k−epsilon_k). [Pinned proof and verification](research/schmidt-k-strict-purity-ball/README.md). No optimality claim; version 2 preserved.

<!-- BEGIN CITABLE CATALOGUE -->

## Featured and citable research results

A curated selection of substantial results with standalone mathematical manuscripts. See each proof for its exact scope, prior work and limitations.

| Selected result | Main mathematical result | Verification | Paper |
| --- | --- | --- | --- |
| [Frankl’s union-closed families](catalogue/frankl-bound-385.md) | For every nontrivial finite union-closed family, some element has frequency >38.5000001%; the 50% conjecture remains open. | Lean checked; not registered; not registered | [PDF](papers/frankl-bound-385/paper.pdf) · [LaTeX](papers/frankl-bound-385/paper.tex) |
| [Outcome-equality Bell facets](catalogue/problems/outcome-equality-facet-group.md) | A genuine facet reaches the no-signalling maximum in quantum theory: L=5, Q=NS=6. | [Proof 1](catalogue/outcome-equality-bell-facet.md): [Publicly registered in Palomar](https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000066&version=1)<br>[Proof 2](catalogue/outcome-equality-ordinary-v8.md): Lean checked; not registered<br>[Proof 3](catalogue/unanimous-bell-hierarchy.md): Lean checked; not registered | [PDF 1](papers/outcome-equality-bell-facet/paper.pdf) · [LaTeX 1](papers/outcome-equality-bell-facet/paper.tex)<br>[PDF 2](papers/outcome-equality-ordinary-v8/paper.pdf) · [LaTeX 2](papers/outcome-equality-ordinary-v8/paper.tex)<br>[PDF 3](papers/unanimous-bell-hierarchy/paper.pdf) · [LaTeX 3](papers/unanimous-bell-hierarchy/paper.tex) |
| [Quantum state mass production](catalogue/quantum-mass-production.md) | Polynomial optimal amortized CNOT cost, with the same limit without extra qubits. | [Palomar registered](https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000021&version=1) | [PDF](papers/quantum-mass-production/paper.pdf) · [LaTeX](papers/quantum-mass-production/paper.tex) |
| [Song–Chen’s quantum witness rigidity](catalogue/song-chen-witness-rigidity.md) | Nonattainment of extremal negativity and uniqueness of the antisymmetric subspace. | [Mechanical pass](https://github.com/n1stal/conjecture-lab/actions/runs/46991337697); not registered | [PDF](papers/song-chen-witness-rigidity/paper.pdf) · [LaTeX](papers/song-chen-witness-rigidity/paper.tex) |
| [Hare–Sidorov’s Pisot conjecture](catalogue/hare-sidorov-pisot.md) | Sharp conjugate-modulus bounds in all three intervals. | [Mechanical pass](https://github.com/n1stal/conjecture-lab/actions/runs/46802651978); editorial pending | [PDF](papers/hare-sidorov-pisot/paper.pdf) · [LaTeX](papers/hare-sidorov-pisot/paper.tex) |
| [Witt algebra Euler centralizer](catalogue/witt-euler-centralizer.md) | Non-Noetherianity in characteristic zero. | [Mechanical pass](https://github.com/n1stal/conjecture-lab/actions/runs/47059586386); not registered | [PDF](papers/witt-euler-centralizer/paper.pdf) · [LaTeX](papers/witt-euler-centralizer/paper.tex) |
| [Turau’s amnesiac flooding conjecture](catalogue/amnesiac-flooding.md) | Independent counterexample family; prior work and external citations recorded. | [Palomar registered](https://palomar-registry.org/entry?id=PALOMAR-2026-11-26-000065&version=1) | [PDF](papers/amnesiac-flooding/paper.pdf) · [LaTeX](papers/amnesiac-flooding/paper.tex) |
| [Pure quantum states and one PR box](catalogue/problems/gisin-one-pr-classification.md) | Only product and maximally entangled rank-two pure states can be simulated using one PR box for all binary measurements. | [Proof 1](catalogue/gisin-one-pr-box.md): Hosted mechanical verification passed; not registered<br>[Proof 2](catalogue/gisin-binary-one-pr.md): Hosted mechanical verification passed; not registered | [PDF 1](papers/gisin-one-pr-box/paper.pdf) · [LaTeX 1](papers/gisin-one-pr-box/paper.tex)<br>[PDF 2](papers/gisin-binary-one-pr/paper.pdf) · [LaTeX 2](papers/gisin-binary-one-pr/paper.tex) |
| [Exact adaptive PPT-preserving-assisted capacity of general Platypus channels](catalogue/platypus-ppt-capacity.md) | Exact all-profile PPT-assisted capacity, matching protocol and adaptive strong converse. | [Mechanical pass](https://github.com/n1stal/conjecture-lab/actions/runs/47227173658); not registered | [PDF](papers/platypus-ppt-capacity/paper.pdf) · [LaTeX](papers/platypus-ppt-capacity/paper.tex) |
| [Sharp quantum nonlocality measurement-setting cutoff](catalogue/quantum-setting-sharpness.md) | Quantum correlations attain the exact measurement-setting cutoff for every allowed parameter. | [Mechanical pass](https://github.com/n1stal/conjecture-lab/actions/runs/47229060272); not registered | [PDF](papers/quantum-setting-sharpness/paper.pdf) · [LaTeX](papers/quantum-setting-sharpness/paper.tex) |
| [The critical weight of separating union-closed families](catalogue/falgas-ravry-critical-weight.md) | Sharp general asymptotics for separating union-closed families, resolving two intended conjectures. | [Mechanical pass](https://github.com/n1stal/conjecture-lab/actions/runs/47220911044); not registered | [PDF](papers/falgas-ravry-critical-weight/paper.pdf) · [LaTeX](papers/falgas-ravry-critical-weight/paper.tex) |
| [Clarisse Conjecture II.2: optimal Schmidt witnesses](catalogue/problems/clarisse-schmidt-balls.md) | Full optimality conjecture false at every nontrivial Schmidt rank. | [Proof 1](catalogue/clarisse-ii2-all-ranks.md): Hosted mechanical verification passed; not registered<br>[Proof 2](catalogue/clarisse-ii1-rank-two.md): Lean checked; not registered | [PDF 1](papers/clarisse-ii2-all-ranks/paper.pdf) · [LaTeX 1](papers/clarisse-ii2-all-ranks/paper.tex)<br>[PDF 2](papers/clarisse-ii1-rank-two/paper.pdf) · [LaTeX 2](papers/clarisse-ii1-rank-two/paper.tex) |
| [Eccles’s 2013 stability questions](catalogue/problems/eccles-union-closed-weight-stability.md) | Two original rooted-family statements resolved, general linear weight stability, and dense marked-core extension guarantees with sharp uniform two-thirds criterion. | [Proof 1](catalogue/eccles-rooted-families.md): Lean checked; not registered<br>[Proof 2](catalogue/all-m-uc-stability.md): Lean checked; not registered | [PDF 1](papers/eccles-rooted-families/paper.pdf) · [LaTeX 1](papers/eccles-rooted-families/paper.tex)<br>[PDF 2](papers/all-m-uc-stability/paper.pdf) · [LaTeX 2](papers/all-m-uc-stability/paper.tex) |
| [Irreducible non-quantum reversible entanglement](catalogue/f12-irreducible-gpt.md) | A non-quantum irreducible theory admits continuous local symmetries and genuine reversible entangling dynamics, refuting strengthened F12. | [Mechanical pass](https://github.com/n1stal/conjecture-lab/actions/runs/47235260827); not registered | [PDF](papers/f12-irreducible-gpt/paper.pdf) · [LaTeX](papers/f12-irreducible-gpt/paper.tex) |
| [Joint quantum-channel inverse problem](catalogue/c19-joint-choi.md) | Arbitrarily many separated full-rank local errors can yield identical observed qubit laws despite unequal joint Choi purities. | [Mechanical pass](https://github.com/n1stal/conjecture-lab/actions/runs/47244912963); not registered | [PDF](papers/c19-joint-choi/paper.pdf) · [LaTeX](papers/c19-joint-choi/paper.tex) |
| [Borg’s cross-intersection and signed-system conjectures](catalogue/borg-cross-signed.md) | Sharp product/sum extremal laws and precise strict signed-star criterion, building on the recent Chvátal breakthrough. | [Mechanical pass](https://github.com/n1stal/conjecture-lab/actions/runs/47246481303); not registered | [PDF](papers/borg-cross-signed/paper.pdf) · [LaTeX](papers/borg-cross-signed/paper.tex) |
| [Wigner–Husimi multimode sharp bound](catalogue/f19-wigner-husimi.md) | Actual pure physical counterexamples for every m≥3; single and two modes remain open. | [Mechanical pass](https://github.com/n1stal/conjecture-lab/actions/runs/47250402446); not registered | [PDF](papers/f19-wigner-husimi/paper.pdf) · [LaTeX](papers/f19-wigner-husimi/paper.tex) |
| [Wigner physicality and inner interference](catalogue/wigner-inner-interference.md) | Real normalized function satisfies the exact interference identity while its inverse operator is not positive. | [Mechanical pass](https://github.com/n1stal/conjecture-lab/actions/runs/47247792437); not registered | [PDF](papers/wigner-inner-interference/paper.pdf) · [LaTeX](papers/wigner-inner-interference/paper.tex) |
| [Quantitative Baxter nonlinear Fourier theory](catalogue/baxter-four-questions.md) | Four original questions resolved together: three inverse norm-control failures and sharp universal inverse radius 1. | Lean checked; not registered; not registered | [PDF](papers/baxter-four-questions/paper.pdf) · [LaTeX](papers/baxter-four-questions/paper.tex) |
| [Duffus–Sands’s 1999 distributive-lattice inequality](catalogue/duffus-sands-1999.md) | Optimal universal base ≈1.615918 and eventual validity for every real c>1; both original questions answered. | Lean checked; not registered; not registered | [PDF](papers/duffus-sands-1999/paper.pdf) · [LaTeX](papers/duffus-sands-1999/paper.tex) |
| [Stabilizer Rényi entropy: reference-basis classification](catalogue/schmidt-reference-renyi.md) | Universal paired-basis sorting holds exactly at integer orders ≥2; all other positive orders admit physical counterexamples. | Lean checked; not registered; not registered | [PDF](papers/schmidt-reference-renyi/paper.pdf) · [LaTeX](papers/schmidt-reference-renyi/paper.tex) |
| [Arithmetic-progression intersections](catalogue/simonovits-sos-arithmetic-intersections.md) | A 3/2 bound for nonprogression rows and eventual purity of every extremizer, uniform in 2≤k<n. An irrational threshold decides when ordinary intervals alone maximize, including exact ties. | Lean checked; not registered; not registered | [PDF](papers/simonovits-sos-arithmetic-intersections/paper.pdf) · [LaTeX](papers/simonovits-sos-arithmetic-intersections/paper.tex) |
| [Prescribed graph intersections](catalogue/simonovits-sos-graph-intersections.md) | Polynomial bounds for path forests and square grids, tree growth, and a counterexample to universal power-law asymptotics. Polynomial classes also need not be closed under union. Cartesian-product closure fails in general despite the positive square-grid result. | Lean checked; not registered; not registered | [PDF](papers/simonovits-sos-graph-intersections/paper.pdf) · [LaTeX](papers/simonovits-sos-graph-intersections/paper.tex) |

[Full research catalogue](results-index.md) (128 problem records; 137 proof records, including incomplete and prior-work formalizations).

<!-- END CITABLE CATALOGUE -->

<!-- BEGIN GENERATED RESULTS -->

## Verification and source archive

- [Default-branch Lean results](results/README.md): 5 research results plus the known baseline.
- [Public Palomar registrations](docs/palomar-registrations.md).
- [Archived research branches and immutable preflight pins](docs/research-branches.md).
- [Verification methodology](docs/verification.md) · [Research and prior-work policy](docs/research-process.md).

<!-- END GENERATED RESULTS -->

## About the work

Proofs and revisions are grouped by original problem. A partial theorem does not count as a full solution. Every claimed result has a pinned source, documented scope, attribution, and verification status. Machine verification and automated registry review are not human peer review.

[Machine-readable index](results.json) · [BibTeX](CITATIONS.bib) · [Agent index](llms.txt) · [Statement credits](docs/statement-provenance.yaml) · [Apache 2.0](LICENSE)
