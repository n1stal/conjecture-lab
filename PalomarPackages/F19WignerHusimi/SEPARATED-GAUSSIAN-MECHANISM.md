# Exact dimensional threshold for separated pure Gaussian packets
Mathematical companion, 4 December 2026 UTC; independently conceptually
audited. Not a full m=1 or m=2 F19 proof and not Lean-checked.

## Statement
Fix finitely many normalized pure m-mode Gaussian wavefunctions f_i with
arbitrary positive widths, chirps and cross-mode correlations. Fix complex
coefficients a_i (not all zero), and distinct position displacement vectors
b_i. Define Ψ_R(y)=Σ a_i f_i(y-R b_i). Its homogeneous ratio
R_m(Ψ)=4^m ||W_Ψ||₁ / N(Ψ)^2 is the F19 sharp-bound ratio. Let
w_i=|a_i|N(f_i)/Σ|a_j|N(f_j), S=Σ w_i².

Then:
- m=1 or 2: limsup_{R→∞} R_m(Ψ_R)≤S+(2√2/π)(1−S)≤1.
  Every fixed nontrivial mixture with at least two positive weights is
  strictly below 1 for all sufficiently large R. The supremum of limiting
  ratios in this mechanism is 1 in these dimensions.
- m=3: the twelve-packet construction in the main paper has limiting
  ratio >1 (and already gives an explicit finite witness); every such
  separated Gaussian mechanism has limsup≤2^(7/4)/π.
- m≥4: the exact supremum of all limiting ratios in this mechanism is
  2^(m/2)/π, attained as a supremum by two reciprocal squeezed products
  with equal coefficients and arbitrarily large squeeze.

No conclusion for finite overlapping packets, growing collections/squeezing
coupled to R, non-Gaussian packet families, or the full m1/m2 conjecture.

## Limit formula
Put d_i=4^m||W(f_i,f_i)||₁/N(f_i)^2 and
r_ij=4^m||W(f_i,f_j)||₁/[N(f_i)N(f_j)].
L1 tails of the finitely many coherent amplitude envelopes, centered at
R b_i, give N(Ψ_R)→Σ|a_i|N(f_i). More precisely the triangle upper bound
is exact in the limit by localization on disjoint balls of radii proportional
to R, same two-tail bound as in the main proof.

The complex cross Wigner of translated packets differs from the fixed
cross transform by a midpoint translation and modulation at frequency
R(b_i−b_j) in momentum. For any complex L1 integrand H and real frequency
ω tending to infinity in a fixed direction e, one has
  ∫ |Re(e^{iω e·r} H(r))| → (2/π) ∫ |H(r)|.
Proof: average the measure-preserving translation by h e over
0≤h≤π/|ω|. Comparing H(r+h e) to H(r) has error at most
sup_{|h|≤π/|ω|} ||H(·+he)−H||₁→0 by L1 translation continuity.
The remaining phase average is exactly 2/π |H(r)| even if H's phase
is arbitrary or zero. This proves the limit without any Fourier series.

The auto-Wigner expansion and triangle inequality therefore give
  limsup R_m(Ψ_R)≤D+(2/π)Σ_{i≠j} w_i w_j r_ij,
where D=Σ w_i² d_i.
If all unordered midpoint centers (including diagonals) are distinct,
the same tail localization gives equality. Distinct base-three centers
b_i=3^i e1 suffice. This includes the lower example for m≥4.

## Exact Gaussian pair formula
A centered pure Gaussian of quadratic parameter A+i B (A real SPD,
B real symmetric) has Wigner precision
  G = [[A+B A^-1 B, B A^-1],[A^-1 B,A^-1]].
It is real symmetric positive and symplectic (factor lower/upper
triangular B shear and diag(A,A^-1)), detG=1.

For arbitrary such G,H the coherent norm formula from convolution is
  N_G² = 2^m sqrt(det(G+I)).
The cross norm formula is
  ||W(f_G,f_H)||₁=2^-m/2 det(G+H)^(1/4).
One direct derivation avoids metaplectic assumptions: the reduced balanced
beam-splitter Wigner is
  Wσ(s)=2^m (W_G*W_H)(sqrt2 s),
by orthogonal coordinate substitution in the full product Wigner followed
by integrating relative coordinates. For Schwartz Gaussians the marginal
identity is ordinary Fourier inversion. The outer identity in the main
paper gives |Wfg(r)|²=π^-m Wσ(sqrt2 r).
Gaussian convolution precision P=(G^-1+H^-1)^-1 has detP=1/det(G+H),
so |Wfg(r)|=2^(m/2) π^-m det(G+H)^-1/4 exp(-2 rᵀPr).
Integrate to obtain the stated formula. Displacements do not change
either norm.

Use Cayley K_G=(G−I)(G+I)^-1; real symmetric contraction with K_G J=−J K_G
since G J=J G^-1. With C^m coordinate complex structure J, the anti-linear
K_G corresponds to a complex symmetric contraction Z_G (write real
matrix [[A,B],[B,−A]], Z=A+iB). Then K_G K_H corresponds to the
complex-linear product Z_G overline{Z_H}. The exact noncommuting identity
  (G+I)^-1(G+H)(H+I)^-1 = (I−K_G K_H)/2
follows by multiplying the two Cayley expressions. Taking real determinants
and using det_R(complex linear T)=|det_C T|² gives
  r_ij = sqrt(|det_C(I−Z_i overline{Z_j})|).
Since Z_i is symmetric, overline{Z_i}=Z_i^*. Thus
  d_i= sqrt(det(I−Z_i Z_i^*))
     = [Π (1−σ_{i,k}²)]^1/2≤1.
By AM–GM, for m≥2 also
  d_i≤(1−||Z_i||_F²/m)^(m/2)≤1−||Z_i||_F²/m.

## Dimension-dependent upper bound
For i,j put C=Z_i overline{Z_j}, a contraction. By AM–GM of singular
values of I−C,
  |det(I−C)|^(2/m) ≤ ||I−C||_F²/m
     ≤ 2−(2/m)Re Tr C.
Thus r_ij≤(2L_ij)^(m/4) for L_ij=1−ReTr C/m∈[0,2].
For m≥2 the weighted offdiagonal sum obeys
  Σoff w_iw_j L_ij
    =1−S + Σ_i w_i²||Z_i||_F²/m
            −||Σ_i w_i Z_i||_F²/m
    ≤1−D.
No Takagi dilation or boundary optimization is needed.

m=1: r_ij≤√2 and d_i≤1 pointwise since Z_i scalars. Hence desired
S+(2√2/π)(1−S).

m=2: by weighted Cauchy,
  Σoff w_iw_j r_ij≤√[2(1−S)(1−D)].
Let c=2√2/π<1. The limit ratio is at most
  D+c√[(1−S)(1−D)]≤D+c[(1−S)+(1−D)]/2
    ≤S+c(1−S),
using D≤S and c<1. This is exact uniform strict gap for any fixed
nontrivial set of positive weights.

m=3: weighted Hölder with exponent 3/4 gives
  Σoff w_iw_j r_ij≤2^3/4 (1−S)^1/4 (1−D)^3/4
                    ≤2^3/4 (1−D).
Hence limsup≤D+(2^7/4/π)(1−D)≤2^7/4/π.

m≥4: for x∈[0,4], x^(m/4)≤4^(m/4−1)x.
So Σoff w_iw_j r_ij≤2^(m/2−1)(1−D).
Then limsup≤D+(2^(m/2)/π)(1−D)≤2^(m/2)/π.
For lower, take two reciprocal squeezes s,s^-1 in every mode, whose
r_12→2^(m/2) and d_i→0 as s→∞. Equal weights and distinct midpoint
centers give separated limit (2/π)(1/2)r_12→2^(m/2)/π.

This mechanism characterization is grouped with the main F19 result.
