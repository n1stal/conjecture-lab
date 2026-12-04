# Internal independent mathematical review, 3 December 2026 UTC

Scope: one grouped C19 joint inverse research result, mathematical only. These are internal research-worker reviews, not external peer review or Lean kernel evidence.

## Negative constructions

APPT worker derived the rank2×3 and full-rank all-h collision families. The Spin worker independently checked the exact source, probability law, polynomial flip, physical Pauli-channel tensor factorization and strict purity inequalities. Exact sealed main source:
- MATHEMATICAL-PROOF.md SHA256 f3b8213d3b1970560b4619323f9c0a68275740d171904af8f16cc1d965ae968c
- verify_purity.py SHA256 2e95bf4b1412d0f953d32882745ea266b858d7a667f9af76b458ed4bae3f778d, standard-library exact integer calculation PASS.

Independent derivation rechecked Yu–Kos arXiv:2610.31580v1 Eqs. (10),(12)–(18),(43),(44),(61),(62), §VII. Effective joint Choi is tensor product, not composition, and exact observation is Born-weighted normalized matrix only. Each local probability vector is realized by the actual CPTP Pauli channel and Bell basis Choi eigenvectors. The rank-six factor sets and full-rank mixed-radix sums are disjoint and normalize exactly. Same law follows from the finite signed hypoexponential mixture, grouping by ratios using the Laurent coefficients and then Cramér–Wold on Bloch coordinates. The reciprocal-root identity is exact. Independently calculated the positive rank-six purity remainder and all-h x^7C factorization, both matched the manuscript. No mathematical gap found.

Prior credit and limits: Gu's Nov30 issue #51 and the Dec1 maintainer disposition explicitly settle the earlier single-site rank-four question and leave joint rank≥6 open. Gu's method also identifies D≥3 and gives high-rank pair tests. The h=1 setting of our formula is exactly Gu's q^6=1+q+q² pair, not new. The frozen companion repository links themselves were inaccessible (web/raw/contents API), so broad priority over Gu's high-rank algebraic methods is not asserted. We found no accessible physical joint tensor factorization covering the residual question. See exact source links in main proof.

## Positive comparison class and prescribed-rank extension

Spin worker derived the reciprocal-symmetric identifiability theorem and arbitrary mixed-rank extension:
- BINARY-POSITIVE-AND-MIXED-RANKS.md SHA256 c432490377696627f366df10f519af7cc74bdd7939b9381906e9a8e3eeb15515.

APPT worker independently reviewed the entire exact note and reported mathematical PASS:
- Rank CDF asymptotic and dominated convergence correct, including repeated eigenvalues.
- Rational partial-fraction Gamma mixture, entire exponential-polynomial g continuation on Re s>−r and largest-term positive nonzero asymptotic.
- Reciprocal coefficient reflection sign and powers checked; symmetric perturbation covers central repeated entries and extends reflection.
- Equal Born law implies exact equation (6), ratio eventually (indeed for s≥0) periodic; positive real asymptotics force finite limit and then constant; normalization gives a=b; Mellin logarithmic characteristic-function uniqueness yields identical Laplace polynomials.
- Exact reciprocal-symmetric comparison class correctly restricted, not uniqueness against arbitrary spectra.
- Mixed rank2×3 interval factorization and reciprocal eta root correct, independently expanded x^10 C positive identity exactly.
- No gap located. All-ternary-only fixed rank profiles remain unresolved.

Both sides agree that the work is grouped under one C19 inverse problem: negative joint identifiability for every h≥2 full-rank profile, and every profile with rank4 or mixed rank2+rank3; positive for the all-rank≤2 comparison class. This is not a complete classification of arbitrary spectral fibers, finite-sample stability or finite-density correlation. No author contact, external publication or registry submission performed. Full Lean measure-theoretic verification remains pending.

## Quantitative inverse stability and sharp finite-sample rate

Spin worker derived the D>=3 globally stable coefficient inverse and matching minimax rate for i.i.d. exact conditional matrix samples. APPT worker independently checked the entire mathematical note, including the literal Yu–Kos Born law and Gu's open quantitative caveat:
- Original reviewed source SHA256 2f3ac65ddf44f8e81f03c8d9fe8ecd1509731397138708a895e6883a1839b546.
- The present note repairs only the accidental display backspace before "ar f" and adds the review record.

Independent conceptual audit PASS:
- Born-weight cancellation, ordered tuple counting, uniformly [0,1]-bounded features for all retained D>=3, exact moment ratios and compact positive inverse.
- Fractional Laplace identity including padded zeros, odd-positive-root sign polynomial and coefficient l1 bound, compact positive lower integral (including factor endpoints), yielding global Lipschitz control of elementary symmetric coefficients.
- Rouche clustered disks, multiplicity and sorted matching, finite measurable-grid estimator and Hoeffding upper rate.
- Matching lower exponent from real-root constant-polynomial perturbation, actual symmetrized complex Gaussian Taylor coefficients and weighted raw chi-square bound; product testing and physical Weyl-channel realization.
- Correct fixed-D lower for unrestricted rank<=R, D-uniform upper, not a tomography or finite-time result and no lower claim for every restricted factored profile.
- Source issue #51 maintainer disposition (Dec 1) explicitly leaves finite-sample stability open; Gu's exact D>=3 inversion is prior and credited. No identical quantitative theorem was located by bounded search; no categorical priority claim.

No mathematical gap found. This supersedes the earlier paragraph's exclusion of a quantitative theorem: the original v2 note was only about qualitative joint collisions and reciprocal comparison, whereas grouped v3 includes the mathematically audited sharp statistical stability theorem. Still no full Lean certificate, publication, or outreach.
