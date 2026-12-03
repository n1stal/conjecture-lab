# Clarisse II.2 fails in every Schmidt rank k≥2 (3 Dec 2026)

**Status:** complete general mathematical proof, independently mathematically
audited and strictly Lean-verified. The explicit k=3,d=4 instance
also strictly passed Lean and independent audit, with
the exact conjectured optimum, strict inequality for the actual robustness infimum,
and a true witness separator. The result below
strengthens the same counterexample rather than resolving an additional
conjecture. The additional verified Schmidt-two counterexample below covers k=2 as well. No claim about Conjecture II.1 for k≥3.

The source and unnormalized random-noise convention: Clarisse, arXiv:quant-ph/0512012v1, §II.B Conjecture II.2, J Phys A
39 (2006), 4239–4249, DOI 10.1088/0305-4470/39/16/010. Refute the intended
diagonal filtered witness optimality, not merely the printed normalization.
The conjecture is repeated in Clarisse's 2006 thesis (arXiv:quant-ph/0612072),
§2.4.2, pp.65–66, Conj.2.4.2, Eqs.(2.11)–(2.12); both sources display the
same d² normalization discrepancy. The strict inequality persists if all
noise coefficients are consistently rescaled to I/d².

## Theorem for k≥3
For every integer k≥3, take d=k+1 and the pure unit vector of Schmidt
amplitudes
    b=(2,2,1,...,1)/sqrt(k+7) in C^(k+1)⊗C^(k+1).
Its actual unnormalized random Schmidt-k robustness R_k(b) is strictly
greater than the largest normalized witness lower bound in the conjectured
nonnegative symmetric diagonal-filter family. Consequently that family
is not sufficient in any Schmidt rank k≥3.

## 1. Every maximizing filter is positive and group-constant

Let
    N(a)=(Σ_i a_i b_i)^2 − k Σ_i a_i² b_i²,
    D(a)=k(Σ_i a_i)^2−Σ_i a_i².
On nonnegative nonzero a, D≥(k−1)Σ a_i²>0. The ratio N/D is homogeneous
of degree zero; its maximum λ is therefore attained on the compact
simplex Σ a_i=1, a_i≥0. It is positive: choosing a_i proportional to
1/b_i makes all products a_i b_i equal and positive, giving N>0 since
d=k+1.

Every maximizer has full support. With at most k nonzero coordinates,
Cauchy–Schwarz implies (Σ a_i b_i)^2≤k Σ a_i² b_i², so N≤0.

Let a denote a strictly positive maximizer. For all nonnegative vectors z,
the quadratic Q(z)=λD(z)−N(z) is nonnegative, and Q(a)=0. Since each a_i>0,
small independently signed coordinate perturbations are permitted. The
linear term of Q(a+t e_i) must vanish. Writing S=Σ a_i and M=Σ a_i b_i,
this gives the exact stationarity relations
    b_i M−k a_i b_i² = λ(k S−a_i).                        (1)
No differentiability of an optimum selector is needed.

Also Cauchy in all d=k+1 coordinates gives N≤Σa_i² b_i². Thus
    λ≤max b_i²/(k−1)=4/[(k+7)(k−1)]
       <k/(k+7)=k min b_i²,
because k(k−1)≥6. For two equal b_i, subtract (1), obtaining
(k b_i²−λ)(a_i−a_j)=0. Hence the maximizing weights are equal within
each of the two amplitude groups.

The rest of the proof applies to arbitrary two distinct positive
amplitudes x,y with multiplicities u,v≥2, u+v=k+1, whenever this strict
λ<k min(x²,y²) holds. For the explicit family u=2,v=k−1,
x=2/sqrt(k+7), y=1/sqrt(k+7), so all hypotheses hold.

Write a,c>0 for the two maximizing filter values, p=ax, q=cy,
S=ua+vc, M=up+vq. Multiply (1) by the corresponding filter value:
    p(v q−(v−1)p)=λ a(kS−a),                            (2)
    q(u p−(u−1)q)=λ c(kS−c).                            (3)
Here u−k=1−v and v−k=1−u.

## 2. Saturated actual physical cone forces a four-index moment

The diagonal filtered reduction witness is
    W=(D_a⊗D_a)(I−|Ω><Ω|/k)(D_a⊗D_a)†,
with D_a=diag(sqrt(a_i)) and Ω=Σ|ii>. It is k-block-positive because
rank≤k matrices C satisfy |Tr(D_a C D_a)|²≤k||D_a C D_a||_F²,
by orthogonal column-space projection and Hilbert–Schmidt Cauchy.
For nonzero matrices equality forces D_a C D_a to be a scalar multiple
of a rank-k orthogonal projection P. This is precisely the argument
in the k3 proof and works for all k.

For X=P_ψ+λI, the pairing Tr(W X)=(λD−N)/k is zero at the
positive maximizing a, and nonnegative for every allowed filter. If
X were in the true SN_k cone, every nonzero filtered coefficient
matrix in any finite rank≤k decomposition would therefore be a
scalar multiple of a rank-k orthogonal projection on C^(k+1).

Complementary rank one is decisive: for i≠j, if P_ii=q_i then
    |P_ij|²=(1−q_i)(1−q_j), and
    q_i q_j−|P_ij|²=q_i+q_j−1.
Thus the alternating sum over four indices
    [Y_(ii),(jj)−Y_(ij),(ij)] + [Y_(hh),(ll)−Y_(hl),(hl)]
   −[Y_(ii),(hh)−Y_(ih),(ih)]−[Y_(jj),(ll)−Y_(jl),(jl)]
vanishes on every conic mixture Y of vectorized rank-k projections,
using distinct i,j,h,l (or real parts). With i,j the first group, h,l
the second, the actual Y=(D_a⊗D_a)X(D_a⊗D_a)† has correlated
entries (a_i b_i)(a_j b_j) and offdiagonal populations λ a_i a_j.
Therefore the necessary identity is
    (p−q)^2 = λ(a−c)^2.                                 (4)

## 3. The moment identity contradicts the maximizing equations

Set P0=p/sqrt(λ)>0, Q0=q/sqrt(λ)>0. Equations (2)–(4) become
    P0 (v Q0−(v−1)P0)=a(kS−a),                         (5)
    Q0 (u P0−(u−1)Q0)=c(kS−c),                         (6)
    (P0−Q0)^2=(a−c)^2.                                  (7)
If a=c, (7) forces P0=Q0, so ax=cy and x=y, impossible.
Hence Δ=a−c is nonzero. Subtracting (6) from (5) gives
    (P0−Q0)[(u−1)Q0+(v−1)P0]
      = −Δ(kS−a−c).                                    (8)
Both bracketed factors are positive:
u,v≥2, P0,Q0,a,c>0, and kS−a−c=(ku−1)a+(kv−1)c>0.

By (7), P0−Q0 equals either Δ or −Δ. The plus sign contradicts (8)
after division by the nonzero Δ and positivity. Thus P0−Q0=−Δ.
Cancel −Δ from (8); substitute P0=Q0−Δ:
    (k−1)Q0−(v−1)Δ = kS−a−c.
Using u+v=k+1, S=ua+vc and Δ=a−c, this rearranges to
    (k−1)Q0=(k−1)(S+a),
so Q0=S+a and P0=S+c. Substitute these into (6):
    (S+a)(a+(k+1)c)=c(kS−c).
But the left-hand side is strictly greater than S(k+1)c,
whereas the right-hand side is less than Skc. Contradiction.

Hence X=P_ψ+λ I is outside SN_k. As in the k3 argument the cone
is closed and upward-closed along positive identity noise; the
feasible slice is nonempty (e.g. ε≥1 by Gurvits–Barnum or the
prior k2 white-noise result). Thus its infimum is attained and
strictly greater than λ. Since λ is the maximum over precisely
the conjectured normalized filter family, the intended equality
is false for every k≥3.

## Remarks
The argument shows a continuum of counterexamples, with any two positive
distinct amplitude values each repeated at least twice satisfying
max(x²,y²)/min(x²,y²)<k(k−1). The explicit ratio-two family is merely
a simple choice for every k. The fact that k=2,d=3 has no four distinct
coordinates explains why this particular complementary moment does not
disprove that branch. The Schmidt-two result below uses a different principal-minor moment in local dimension four.

## Explicit algebraic k=3 certificate

See Section 5 of the [paper](paper/paper.pdf) and the pinned pre-audit mathematical certificate in [EXACT-K3-MATHEMATICAL-SOURCE.md](verification/EXACT-K3-MATHEMATICAL-SOURCE.md). The exact optimizer is t=(sqrt(4801)-15)/88, lambda=2(1-t)/(5(6+5t)). The strict verified endpoints also exclude the literal factor-sixteen printed normalization and include a genuine Hermitian separating witness. All status and attribution details are in [FINAL-VERIFICATION.md](verification/FINAL-VERIFICATION.md).

## The independent Schmidt-two extension (strictly verified)

# A Schmidt-two counterexample to Clarisse II.2 (3 Dec 2026)

Status: complete mathematical proof, independently audited and strictly Lean-verified. This strengthens the same II.2 disproof from all k≥3 to
every k≥2. It is not a further white-noise Conjecture II.1 claim.

Take local dimension 4, k=2 and positive normalized Schmidt amplitudes
b=(x,x,y,y), where 2(x²+y²)=1 and 7/2 < x/y < 7. In particular
x=4/sqrt34, y=1/sqrt34. Write the same normalized witness numerator
N(a)=(Σ a_i b_i)^2−2Σa_i² b_i² and denominator
D(a)=2(Σa_i)^2−Σa_i². Set λ=2xy/7.
For every real filter a, A=(a0+a1)/2, C=(a2+a3)/2,
V=(a0−a1)^2/2, Z=(a2−a3)^2/2. Exact expansion gives
  N_sym=8xy A C,   D_sym=6A²+16AC+6C²,
  N=N_sym−2x²V−2y²Z, D=D_sym−V−Z.
Therefore
  λD−N=6λ(A−C)^2+(2x²−λ)V+(2y²−λ)Z≥0.
Indeed λ>0, λ<2y² since x/y<7, and λ<2x². At a=(1,1,1,1)
all terms vanish. For nonnegative nonzero a, D>0, so the exact
supremum over the original normalized filter family is λ.

For X=Pψ+λI and the all-ones maximizing filter, the unfiltered
reduction witness W=I−ΩΩ†/2 has Tr(WX)=0. If X were SN2, every
nonzero rank≤2 coefficient matrix in its finite decomposition
would be a scalar multiple of an orthogonal rank-two projection,
by the trace/rank equality (same rigorous lemma as earlier).

Every orthogonal projection P is PSD. Consequently its two-by-two
principal minors are nonnegative:
  P_ii P_jj − |P_ij|² ≥0 for all distinct i,j.
For the projector of its vectorized coefficient matrix, this is
a real linear entry functional (Re Y_(ii),(jj)−Y_(ij),(ij)).
It must therefore be nonnegative on their conic mixture X.
But for indices 2,3 in the small-amplitude group, the actual X
has value y²−λ<0 because x/y>7/2. Contradiction. Thus X∉SN2
and by the same closed feasible-noise argument R2(b)>λ=L2(b).

For the explicit normalized b=(4,4,1,1)/sqrt34, λ=4/119,
and y²=1/34, giving y²−λ=−1/238<0 exactly.

Together with the independently audited and strictly formalized
all-k≥3 family, this proves that the proposed symmetric diagonal
filtered witness family fails in every k≥2. For k=1, the meaningful
normalized lower bound, excluding zero-trace filters, is the
weighted average of products b_i b_j over pairs with weights
a_i a_j≥0. Its maximum is the largest pair product, attained by a
two-coordinate filter. This equals the classical pure-state
Vidal–Tarrach random robustness; no novel k1 claim.

Primary source: Clarisse, arXiv:quant-ph/0512012v1, §II.B, Conjecture
II.2, Eqs22,38–40; J Phys A 39 (2006) 4239–4249,
DOI 10.1088/0305-4470/39/16/010. Prior k1 formula credited to
Vidal–Tarrach, arXiv:quant-ph/9806094.
