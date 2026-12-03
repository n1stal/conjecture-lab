# Exact scope and attribution

Conjecture Lab research, 3 December 2026. AI-assisted theorem research and formalization; no registry submission, priority certification, or human peer review is represented.

## Original problem

Felix Leditzky, Debbie Leung, Vikesh Siddhu, Graeme Smith, and John A. Smolin, *The platypus of the quantum channel zoo*, arXiv:2202.08380v2 (13 June 2023), §6, equations (89)–(92):
https://arxiv.org/html/2202.08380v2#S6

For each retained subset M of n qubit sites the source permits a separate arbitrary density matrix ω_M, independently tensored with the same mixed qubit Q on the omitted sites Mᶜ. It asks whether the von Neumann entropy of their weighted mixture is minimized by all retained states being products of a common largest-eigenvalue eigenvector of Q. The source fixes the eigenbasis in (89); its basis symbol 1 is the largest eigenvalue, while the Lean diagonal model uses Boolean false for that eigenvector. Relabeling the two symbols is the only difference. The formal matrix definitions are actual tensor-product coordinate formulas, not classical approximations.

**Scope:** all n, all probabilities supported on |Mᶜ|≤1, all common qubit noise spectra, all independent mixed and entangled retained states. A finite spectator retained in every branch is allowed. If a singleton mask occurs with probability r and site i conditional probability p_i, with q the lower noise eigenvalue, the exact aligned entropy (natural log) is
    h(rq)+rq H(p),   h(x)=−x log x−(1−x)log(1−x).
Setting spectator type to Unit gives the source qubit setting. In general the theorem does not answer masks with two or more omitted sites. It does not claim the full conjecture, arbitrary local dimension >2, general quantum capacity, or stronger spectral majorization.

## Relation to prior results

Mohammad A. Alhejji and Emanuel Knill, *Towards a resolution of the spin alignment problem*, arXiv:2307.06894, Communications in Mathematical Physics 405, 119 (2024), especially Theorem IV.7: https://arxiv.org/html/2307.06894
The integer Schatten-moment comparisons do not establish the von Neumann entropy comparison at arbitrary real order. Their two-projection analysis is also not an arbitrary number of one-erasure branches.

Zhiwei Song and Lin Chen, *A counterexample to the strong spin alignment conjecture*, arXiv:2603.25410v1, §II: https://arxiv.org/html/2603.25410v1#S2
Their counterexample to the strengthened majorization statement lies exactly in our white one-erasure scope (three qubits, independently chosen two-body retained programs). Their entropy calculation does not refute the original conjecture. Our argument establishes the original entropy inequality in that entire infinite-size regime, while explicitly making no majorization claim.

A search on 3 December 2026 for "spin alignment conjecture single erasure", "singleton entropy", "at most one noisy spin", and the original/related papers did not reveal a prior exact all-size subsingleton entropy theorem. This is a preliminary novelty check, not exhaustive priority clearance. For any public paper or outreach, further bibliographic and independent mathematical review is required.

## Reproducibility

Lean 4.36.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9. Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The checked modules use actual Mathlib complex matrices, positive-semidefinite/Hermitian propositions, spectral theorem, finite sums and real logarithms. In particular none of the quantum entropy identities or data-processing steps are axiomatic imports from an unverified external library; the proof develops the needed positive-definite joint convexity and handles singular limits directly.
