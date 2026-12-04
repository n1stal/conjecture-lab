# Source/model and clean-replay audit
## Published statement, fidelity
Zacharie Van Herstraeten and Nicolas J. Cerf, *Wigner entropy conjecture and
the interference formula in quantum phase space*, Phys. Rev. A 112, 062207
(2025), DOI 10.1103/1ftk-dm7l, Appendix B p.062207-10; arXiv:2411.05562v2
Appendix B p.11. Rechecked primary arXiv PDF lines 1072–1090 and publisher
version: the question is exactly whether a real normalized function F
satisfying F*F=2πL₂[F²] must correspond to a positive-semidefinite operator.
No assumption of pointwise nonnegativity on F is made; the proposed
implication is stronger than merely selecting pure states among genuine
density operators. We credit the authors' general cross formula (19) and
its cited signal-analysis antecedents Janssen [23] and Hlawatsch [24].
Bounded literature review only, no first-priority or Wigner-entropy claim.

## Actual strict declaration
InnerRaw.lean SHA 84ca27da0bcc2d8d6d3ddfb38231f7030eef63d73d134cb0ef713539170090b7.
The raw surface InnerInterference.appendixB_raw_counterexample directly
quantifies a real function G:ℝ×ℝ→ℝ and a complex compact smooth test wave a.
It states Integrable G, true Lebesgue mass 1, C∞ and compact support of a,
L¹ momentum fibres and all convolution integrands, the actual identity
for every real phase point with scale (2π)/4 and arguments z/2, L¹ inverse
momentum integral for every actual u,v, joint L¹ of the quadratic
integrand, and the actual iterated inverse-Weyl quadratic value −1.
No auxiliary proof-definition names occur in that raw statement.
The mathematical Schwartz regularity of G is not a separate Lean
conjunct and is not needed by the literal question.

InnerCounterexample.lean SHA 4ca909a57804ed2a598f555ce135447b5b0bd29a3a6d5319a3fff2390b5f97da
additionally has the exact physical-kernel predicate and the negation
proved by the actual same test wave. These are ordinary Bochner/Lebesgue
integrals, not finite-phase substitutes. Neither a physicality theorem
nor the interference formula is assumed in the proof.

InnerPackets builds normalized real compact smooth waves at centers
0,10,30 using Real.smoothTransition(1−x²); proves actual orthogonality.
InnerPartialFourier gives joint compact kernel and uniform fibre L¹,
true vertical Fréchet derivative, direct whole-line integration by parts
twice, quadratic momentum decay, joint/fibre L¹ and stock ordinary
Fourier inversion with actual scaling. InnerWigner proves actual
inverse kernel W_fg, normalization, momentum reflection and
conjugacy, and disjoint unordered-pair position strips.
InnerCrossInterference proves the exact cross formula by expanding
only the second momentum transform, Fubini with true integrability,
inversion of the first, and two ordinary affine substitutions with a
compact-support Fubini swap. InnerSigns proves the actual finite sign
algebra and negative vector evaluation. InnerCounterexample combines
the actual analytic kernels and exact sign sum; realness and even
momentum are established, so the internal positive-momentum Fourier
convention agrees precisely with the paper's positive-phase inverse
of its negative-momentum convention.

Independent semantic inspection of the exact InnerRaw and
InnerCounterexample source hashes above passed: literal real normalized
phase function, factor, all-point equation, actual inverse sign, genuine
compact C∞ test and joint integrability, negative quadratic −1, excludes
any PSD operator, not merely a discrete stand-in. Independent mathematical
derivations of the separated-packet construction and additional
mathematical classification, trace-norm/Lp and finite-Fock arguments
also passed. No human review claimed; additional arguments not encoded
in the strict Lean endpoint.

## Reproduction and exact receipts
Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Seven module-system source files were accepted under warningAsError=true,
single guarded serial compiler. Fresh replay in a separate source directory
and initially empty output reproduced every .olean, .olean.private,
.olean.server, .ir and .ir.sig byte-for-byte for all seven modules.
The exact six local import edges and dependency public/private objects
match. The original six-module staged receipt initially used an old
plain-import regex, so its local edge fields were empty; preserved
STAGED-RECEIPTS-ORIGINAL.jsonl has that historical record. The current
STAGED-RECEIPTS.jsonl augments the recorded source/artifact bytes with
the actual public-import edges from those unchanged files. Fresh replay
used the corrected edge/private-object checker. All four cache repairs
compiled exact pinned source bytes after comparison with git blobs;
only the formerly missing PolynomialExp, SmoothTransition, PeakFunction
and Inversion public modules were restored. CACHE-RECEIPTS and logs
contain their exact artifact hashes. No external unverified proof
dependencies or cache source modifications.

Final declarations in staged and fresh logs:
* InnerInterference.actual_inner_counterexample:
  object 8c8fa5adf81a95514d3e1e3b7cee9d92c2c2d66229168e487ece33bf3105c28c.
* InnerInterference.appendixB_raw_counterexample:
  object 26fe948795aa8ad482bfdf1da7dc23019b9661c4f908cf9f93cf817b393c6d0c.
* InnerInterference.W_cross_convolution, inverseW, partial_integrable.
All reported axiom lists are exactly propext, Classical.choice, Quot.sound.
No sorry/admit/no theorem-premise proxy. The raw physical disproof is
the verified result; arbitrary-rank phase classification, unbounded
negativity, moment/Lp statements and finite-Fock rigidity are mathematical
companions only. This package contains no compiled objects.
