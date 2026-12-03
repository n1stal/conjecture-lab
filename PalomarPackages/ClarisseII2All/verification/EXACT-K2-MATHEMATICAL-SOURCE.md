# A Schmidt-two counterexample to Clarisse II.2 (3 Dec 2026)

Status: complete mathematical proof candidate pending independent audit
and strict Lean. This strengthens the same II.2 disproof from all k≥3 to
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
