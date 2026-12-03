# Independent audit: ABMS spectral negativity/reduction inclusion

3 December 2026. Exact manuscript SHA256
b4ccf03660dae018366b59f4c46c840600365b35117f6ff48b0022d69ba54e29.
Mathematical audit PASS; no gap found. No independent Lean replay
or worldwide priority determination yet.

Primary arXiv:2604.02420v4:
https://arxiv.org/html/2604.02420v4
Definition 2 Eq(7) defines physical negativity using trace norm of
partial transpose; Definition 6 distinguishes exact attained
NEGFS value from the sublevel set (the text immediately says the SETS
omit attainability). Eq(37), Definition 9 define PREDFS_k through
(id tensor RED_k)(U rho U*)>=0 for every global unitary U, RED_k(X)=
Tr(X) I-X/k. Section 5.4 immediately after Eq(46) explicitly leaves
spectral set inclusion NEGFS_{(chi-1)/2} subset PREDFS_chi unknown.
The manuscript is therefore the actual open spectral sublevel question,
not a non-FS proxy. The prior trureturing dossier
https://www.trureturing.org/research/abellanet-vidal-muller-rigat-rico-sanpera-2026-negativity-reduction-inclusion/
explicitly records that it refuted the ordinary inclusion only,
and its scope assessment says the global-unitary FS case was not
addressed. Credit this prior ordinary refutation.

Let 2<=k<m<=n, s=n(m-k), P projected onto normalized rank-(k+1)
equal-Schmidt ray, Q basis projection onto all rows i>=k excluding
(k,k). They are orthogonal and ranks 1,s-1. Thus rho=(P+Q)/s
has PSD, trace1, Frobenius norm squared1/s, exactly. Physical partial
transpose is an entry permutation preserving Frobenius norm and
Hermiticity/trace. Global-unitary conjugation also preserves Frobenius
norm. Cauchy--Schwarz on all mn real eigenvalues bounds actual trace
norm by sqrt(mn/s), hence negativity <= (sqrt(m/(m-k))-1)/2
<= (sqrt(k+1)-1)/2 < (k-1)/2, using m-k>=1 and k^2>k+1. This
holds uniformly on the entire physical unitary orbit.

Independently recomputed Alice diagonal marginal of X=P+Q:
1/(k+1) on i<k; n-1+1/(k+1) on i=k; n on i>k.
For v=sum_{i<k}|ii>+t|kk>, Qv=0; <v,Pv>=(k+t)^2/(k+1).
The actual reduction pairing simplifies to
 -2t/(k+1)+[n-1+(k-1)/(k(k+1))]t^2.
At t=1/[n(k+1)], bracket<n gives < -t/(k+1)<0.
Thus even the identity unitary violates PREDFS, regardless of the
other orbital orientations.

Full rank extension: epsilon=gamma/4, gamma=1/[sn(k+1)^2]
is positive <=1; original witness strictly below -gamma. Purity of
rho_e=(1-epsilon)rho+epsilon I/(mn) equals
(1-epsilon)^2/s+(2epsilon-epsilon^2)/(mn)<=1/s. Normalized identity
reduction contributes at most epsilon, since v norm squared k+t^2
<=k+1<=m. Total < -(1-epsilon)gamma+epsilon<=-gamma/2.
All constants and strict inequalities valid. For k=1 with arbitrary
positive threshold, the same calculation works as m grows; it is
compatible with zero-negativity/PPT implying reduction.

Optional clarification if one wishes to meet the source's *attained*
NEGFS value terminology as well as its set definition: for alpha in
[0,1], rho_alpha=(1-alpha)rho_e+alpha P. The SAME reduction witness
is strictly negative at P, with pairing
-2t/(k+1)+(k-1)t^2/[k(k+1)]<0, hence throughout the segment. Absolute
negativity (max over compact unitary group of the trace-norm formula)
is continuous, e.g. the max is Lipschitz in Frobenius norm via
sqrt(mn) norm comparison and PT/unitary isometries. At alpha=0 it
is below (k-1)/2; at alpha=1 it is (m-1)/2, since a global unitary
can map any pure vector to the maximally entangled rank-m vector.
By IVT some 0<alpha<1 has attained absolute negativity exactly the
threshold, preserves full rank, and still fails the actual reduction.
This optional enhancement is mathematical only unless separately
formalized; not required by §5.4 sublevel set inclusion.
