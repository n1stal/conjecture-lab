# Verification and provenance, 2026-12-03

## Strict result

`lean/FullStatement.lean`, `ErasureHC.original_case1_full_false`, negates the entire universal p,q,n,ε,X statement of Bao–Dong–Ou–Yao Case 1 using **actual singular-value Schatten norms**. `ErasureCounterexample.lean` defines the full n-qubit bitstring matrix basis, normalized partial trace embedded with identity on erased coordinates, and exact raised expressions for p=2,q=8, then proves PSD diagonal projection witness with exact 67/896 versus 56/896. `FullStatement.lean` uses Mathlib Hermitian spectral theorem and trace conjugation to connect arbitrary real exponents to the certified even powers, finishing the original full quantifier statement. The only witness uses n=1, for which both normalized partial traces are explicitly proved (empty set identity, full set normalized scalar times identity); the normalized norm of such embedded scalar is precisely that of the original scalar. Thus no ambiguity about erasure indexing, PSD or matrix norms is needed to obtain the refutation.

Both modules fresh source-only strict replay PASS at pinned Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. All printed axioms are exactly `[propext, Classical.choice, Quot.sound]`. See `lean/clean-replay.log` and portable `lean/replay-clean.sh`. No sorry/admit/axiom declarations. This is a local strict Lean replay, not a Palomar hosted review or human peer review.

## Mathematical extensions

Exact independent audit by another research worker passed the two notes `PROOF.md` (sharp cross-2 repair, p>2 sufficient and lower p interpolation) and `QUDIT-WEIGHTED-TENSORIZATION.md` (exact heterogeneous biased qudit integer-output multiplicativity and all uniform dimensions sufficient existence). The additional `SCALAR-SHARP-ONE-SPIKE.md` and `BIASED-EXACT-SCALAR.md` strengthen the scalar/biased result. Both exact source hashes have now also passed an independent mathematical audit of the ALT/Birkhoff diagonal reduction, the complete weighted moment extremizer and smallest-atom optimization, the weighted King induction, and the sufficient-region argument. All extension notes are **independently audited mathematical proofs**, not yet whole-theorem Lean formalizations. Do not present their entire claims as Lean-verified. Credit to cited published King, Watrous, Nair–Wang and Dong et al. norm compression/PODS methods is explicit. No separate outreach, public filing or novelty claims by this worker.

## Primary-source audit

- [arXiv v1 (Nov 24, 2023)](https://arxiv.org/html/2311.14321v1) originally asserted the same Case 1 condition; Appendix D Lemma D.3 contains the same misapplied Nair–Wang base case.
- [arXiv v2 (Apr 30, 2025)](https://arxiv.org/html/2311.14321v2), current abs revision history at check, contains the exact formula as Theorem1.2, Remark1.3 Eq.(10), and Theorem3.2 Case1. Appendix D again invokes classical NW16 without parameter restriction. The independently audited correction derives the missing range `q≤2p+2` from NW16 Theorem3, credited to them.
- [CWI record](https://ir.cwi.nl/pub/35176/) for IEEE Trans. Inf. Theory 71(7), 5400–5417, labels its [Jan21, 2026 PDF](https://ir.cwi.nl/pub/35176/35176.pdf) as the author manuscript of DOI 10.1109/TIT.2025.3566485. It contains the same Case1 assertion (PDF pp.6,17) and same Appendix D base. The typeset IEEE final DOI could not be accessed; do not claim its wording was independently read. Focused erratum search by exact title/authors/DOI revealed no correction as of Dec3; not an exhaustive priority guarantee.
- [Nair–Wang original ISIT2016 paper, Theorem3](https://chandra.ie.cuhk.edu.hk/pub/papers/HC/BEC.pdf) specifies the classical correlation boundary validity precisely, and gives the parameter restriction translated in `PROOF.md`; our direct rank-one contradiction and quartic expansion are independent of their theorem.
- [King 2003 primary arXiv](https://arxiv.org/abs/quant-ph/0302069) proves the PSD 2×2 norm compression result used and credited by the corrected tensorization.
- [Kundu–Lalonde, arXiv:2609.05122v1 Theorem32](https://arxiv.org/html/2609.05122v1) reproduces the same unqualified Case1. The exact counterexample applies to it as written. No claim about downstream applications without auditing their actual chosen exponents.
- [Dong–Gao–Ou–Yao–Zhou, arXiv:2606.17729v3](https://arxiv.org/html/2606.17729v3) Thm3.3,3.7 proved integer-q norm-compression/PODS same-dimension fixed-weight exact tensorization. Their §1.4 identifies erasure as desired extension. Our mathematical integer theorem adapts their method to rectangular erasure output and changed reference state; they did not claim that specific weighted erasure theorem in the checked source.

876eb49da70bff0d573ed1389756c53cec4cb0668b05bcd191b665731f174ba3  PROOF.md
a1e06f5d1985c23e9b0dff36c04dfd3a7d7fa63aff291954ac935ffad7a622c4  QUDIT-WEIGHTED-TENSORIZATION.md
7b80c6446a0ed0a3c8934b1c398f34cb846e767da63efc40ccaa67834edc76bb  SCALAR-SHARP-ONE-SPIKE.md
92be2ae622c997da804088bbbfde011aa6c72687a42c423ea5714e8ddbf513bd  BIASED-EXACT-SCALAR.md
157bdcc4e500d64ab0900dd8d4bf889c4a64daef3f46beb21600c22e8df7d273  lean/ErasureCounterexample.lean
1eba1257c8d24a92e901dd7be1e626aaebd79afbdd0aa59f214ce458759a9b17  lean/FullStatement.lean
10ea75eb3b4d8c33d4f43470db40667bb98e829f8f13e126cac03fb31d13da23  lean/clean-replay.log


## Final consolidated paper and literal source port

The eight-page `paper/paper.pdf` consolidates the independently audited diagonal witness, source-based prior attribution, weighted one-letter scalar theorem, exact uniform and biased qubit cross-two tensorization, exact heterogeneous qudit $2\to q$ integer-output tensorization, and sufficient bounds in other exponent ranges. Its source is `paper/paper.tex`. No part of that extended mathematical scope is asserted to have full Lean certification. The paper discloses substantial AI assistance and describes the independent mathematical audits accurately.

A separate positive-n Palomar module port duplicates the exact original physical definitions in its independent Challenge and solution statement modules and proves the literal original Case 1 negation. It passed fresh strict local Lean replay (five modules) and an independent semantic review of the source predicate. Local structural comparator checking reached both independent-kernel launch steps without identifying a statement mismatch. Kernel launches were blocked by the execution environment's bwrap NETLINK_ROUTE restriction, not a completed negative proof adjudication. No hosted verification or registry acceptance is claimed. The port is source-based, with Nair–Wang (2016) credited explicitly for the earlier classical obstruction.
