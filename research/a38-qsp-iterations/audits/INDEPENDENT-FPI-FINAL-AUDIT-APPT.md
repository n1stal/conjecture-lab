# Independent final A38 fixed-point semantic and source audit
4 December 2026 UTC. Independent mathematical/semantic review by a separately assigned OpenAI Codex research worker; no duplicate compiler. PASS.

Exact final source SHA256:
- FPISolution.lean `66c04b29bfa3b8f03cf66bf268abab99cdfa0ee0b55c64c7d821eb5eabf9dcf8`
- FPIRawStatement.lean `8fe735f4e6f0671518cef686b82cc1d2058b8d347a5fbeea2b37d27696dddab2`

The literal physical complex matrices and the actual fixed-point factor 1/2 match Dong–Lin–Ni–Wang arXiv:2209.10162v3 Algorithm 1, not a proxy recurrence. The positive inside-root complementary factor after outer ±π/4 convention change (real response from the imaginary encoding), with reduced circle variable z=w², matches Wang–Dong–Lin arXiv:2110.04993v2 Theorem 16, §4.2 and Lemma 19.

Independent rederivation checked the three-coordinate formula, all local Jacobian entries, triangular strict attraction along the admissible path, exact Schur polynomial reductions to constant, positive-leading normalization, winding barrier, and disjoint open basins. The direct Horner integer proof's exact multiplier bounds and factorial tail were also checked; the earlier independent full Laurent-matrix and separate scalar integer replay both certify the same strict rational endpoint crossing. The final source uses the actual physical period equivalence from polynomial leading-coordinate peeling, and compact torus wrapping to exclude every subsequence of complete matrices. The independent raw theorem defines the actual unique synthesis map and fixed-point recurrence, rather than assuming an unconstrained auxiliary map.

Scope: the specific rational endpoint is a canonical-lift winding witness; the connected admissible path proves an existential degree-six target of failure to approach the physical maximal branch, even modulo periods. It does not assert residual divergence, failure to converge to every nonmaximal representation, a minimal degree, or a universal small-norm FPI failure. This matches the mathematical manuscript. No scope or mathematical gap found. No outside claim of author endorsement, prior priority, or external verification.
