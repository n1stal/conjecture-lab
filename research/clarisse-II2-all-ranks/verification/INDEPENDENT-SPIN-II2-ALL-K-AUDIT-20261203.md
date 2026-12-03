# Independent mathematical audit: generalized Clarisse II.2

3 December 2026. Audited exact mathematical manuscript SHA256
3ade2b30068e3426219e74c9a60f541e9420d70700449d3bb00bdb2527e0c3ea,
after the independent source and k=3 audit in
INDEPENDENT-SPIN-II2-AUDIT-20261203.md.

PASS, no mathematical gap identified. This extends the same II.2 diagonal
filtered witness optimality counterexample to every k>=3. It does not
resolve II.1 at k>=3 and does not establish truth/falsity at k=2. The
general proof is not yet independently Lean replayed.

- In d=k+1, b=(2,2,1,...,1)/sqrt(k+7) is normalized. D(a)>0 follows
  from (sum a)^2>=sum a^2; homogeneity reduces to compact simplex.
  Equal products a_i b_i imply N>0. Support of size <=k implies N<=0,
  hence each maximizer is strictly positive. Interior perturbations of
  the homogeneous quadratic lambda D-N give exactly stationarity (1);
  no simplex Lagrange multiplier remains because all nonnegative vectors
  satisfy the homogeneous inequality.
- Cauchy-Schwarz in d=k+1 gives N<=sum a_i^2 b_i^2, so
  lambda<=4/[(k+7)(k-1)]<k/(k+7), using k(k-1)>4.
  Equal-amplitude differences of stationarity force group-constant a,c.
  Multiplying (1) by a or c gives exactly (2),(3) since u+v=k+1.
- If equality holds for a nonzero rank<=k filtered coefficient matrix
  C, its column-space projector P has Tr C=<P,C>_HS; Cauchy-Schwarz
  forces rank P=k and C to be a complex scalar multiple of P. With d=k+1,
  I-P is rank one. For i!=j, |P_ij|^2=(1-P_ii)(1-P_jj), hence
  P_ii P_jj-|P_ij|^2=P_ii+P_jj-1. The four distinct indices allow
  the alternating linear combination to vanish each term even with complex
  scalars (the multiplier is the nonnegative squared modulus). Actual
  filtered X has entries p_i p_j and diagonal populations lambda a_i a_j.
  Thus (p-q)^2-lambda(a-c)^2=0 is indeed necessary.
- Independent algebra:
  subtracting (6) from (5) gives
  -(P0-Q0)[(u-1)Q0+(v-1)P0]=Delta(kS-a-c).
  Since both bracketed factors positive and Delta!=0, (7) forces
  P0-Q0=-Delta. Then (k-1)Q0 = kS-a-c+(v-1)(a-c)
  = (k-1)(S+a), by S=ua+vc. Thus Q0=S+a, P0=S+c.
  In (6), uP0-(u-1)Q0 = a+(k+1)c. The resulting
  (S+a)(a+(k+1)c)=c(kS-c) is impossible by strict positivity.
- The finite-dimensional SN_k cone is closed (convex hull of compact
  normalized Schmidt-rank<=k pure states, conic extension with trace
  normalization). Identity noise is separable, the feasible ray nonempty
  by the cited earlier white-noise bound, closed and upward closed.
  Therefore exclusion at maximizing lambda implies strict attained
  robustness gap. This is an inequality for actual SN_k, not a witness
  optimization stand-in.

The general two-amplitude sufficient hypothesis ratio<k(k-1) and each
multiplicity >=2 is exactly what the proof uses. No priority/external
publication claim.
