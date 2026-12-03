# Independent mathematical audit: fixed-m AS/APPT spectral volumes

3 December 2026 UTC. Audited immutable MATHEMATICAL-PROOF.md SHA256
e24ea80d77b3c7956b15386392fc1970dda0d292dc50fdbccfb42c98704644c7.
Result: mathematical proof and literal source scope PASS; no unfilled
mathematical step located. This is private independent conceptual audit,
not Lean certification or comprehensive novelty verification.

## Source and conclusions

Read Tran, arXiv:2611.01492v1,
https://arxiv.org/html/2611.01492v1, Theorem D, section 5 Eq (5.1),
section 7 Proposition 7.1 and Lemma 7.3, and the conclusion lines1240-44.
The prior theorem gives the common fixed-m order, and the conclusion
expressly asks for exact AS/APPT volumes OR their asymptotics relative
to CAS. The pending proof answers precisely the latter, simultaneously
for AS and APPT, for each fixed m>=2 with n>=m tending to infinity.
This uses the same Euclidean probability-simplex volume, not
Hilbert--Schmidt/Haar-induced physical matrix volume. CAS's full-rank
ratio characterization is exactly the source condition. The already
known leading CAS prefactor and outer/CAS constant are credited and
are not themselves novel. Our q^q p^p/(q!p!) equals prior outer constant
q^q p^(p-1)/(q!(p-1)!) exactly. The new saturation for AS and APPT is
the substantive result. AS/APPT->1 is a conditional volume statement;
no finite-dimensional AS=APPT or exact finite volume follows.

## Witness stability (1)

Fix arbitrary Alice orthonormal basis, W=(W_ij). For each unit Bob b,
the m-by-m restriction <b,W_ij b> is PSD by block positivity; its 2-by-2
minor gives |<b,W_ij b>| <= sqrt(<b,W_ii b><b,W_jj b>).
Diagonalizing any unitary U and applying ordinary scalar triangle plus
Cauchy--Schwarz shows |Tr(U W_ij)|<=sqrt(t_i t_j). Maximizing over U
by finite-dimensional polar decomposition gives the nuclear-norm
block bound, including singular W_ij; unitary polar extension exists
for square blocks. Thus ||W||_1<=sum_ij t_ij<=(sum sqrt t_i)^2<=m.
No positivity of offdiagonal blocks was implicitly used.

S=sign(W) with +1 on its kernel is self-adjoint unitary and SW=|W|.
With W_ij=U_ij A_ij, gamma_ij=t_ij-Re Tr(S_ji U_ij A_ij)>=0 since
S_ji is a contraction and A_ij PSD. Their sum is
sum t_ij-||W||_1<=deficit. In (4), Y=(SJ_i U_ij-J_j) sqrt(A_ij);
both maps in parentheses before subtracting are isometries. Direct
HS expansion yields exactly 2gamma_ij, with the indicated S_ji order.
Summing Y sqrt(A_ij) J_j* telescopes to SW-minus-the-block-diagonal
sum, since W=sum J_i U_ij A_ij J_j*. Schatten Hölder and Cauchy--Schwarz
produce sqrt(2m deficit) with no n dependence.

For fixed j, D_ij=S_ij* S_ij are positive contractions summing to I.
The HS norm squared of (S_ij-U_ij)sqrt(A_ij) is
Tr A_ij(D_ij+I)-2 Re Tr(A_ij S_ij*U_ij), hence
2gamma_ij-Tr[(I-D_ij)A_ij]. This uses S_ij*=S_ji (not the unrelated
polar extension U_ji). Thus (5) is valid. For any A>=0, 0<=D<=I,
A-sqrt(D)A sqrt(D)=(I-sqrt(D))A+sqrt(D)A(I-sqrt(D)).
Each term has operator norm at most sqrt(||A||_infty Tr[(I-D)A]):
factor square roots of A and use (I-sqrt D)^2<=I-D and operator<=HS
norm. Hence A_ij <= b D_ij+2sqrt(2gamma_ij t_ij)I, with b=max t_i,
because ||A_ij||_infty<=t_ij<=sqrt(t_i t_j)<=b. Summing block column
and using (3) gives (6), with no omitted dimension factor. (4) plus
(6) gives (7).

u_i=sqrt(t_i), e_i=1/sqrt(m) are unit vectors, <u,e>>=sqrt(1-deficit/m).
Therefore ||u-e||^2<=2 deficit/m, and |t_i-1/m|<=2sqrt(2 deficit/m).
The constant 3sqrt(2m)+2sqrt(2/m)<=4m holds all m>=2, proving (1).
This step controls actual global spectral radius ||W||_infty, not
merely a proxy for a block norm.

## Deterministic criterion (8)

For D>=m^2=p+q the central range q..D-p is nonempty (including
m=n=2); h_j=q there. For j<q, h_j=j, and in the bottom range
ell=D-j in 1..p-1, h_j=ell-m, which may be negative. W0 is PT of the
rank-m maximally entangled projector; swap on the m-by-m embedded
block gives sorted eigenvalues -1/m (q), 0 (D-m^2), +1/m (p).
Its cumulative sum equals -h_j/m in all ranges, even the negative-h
tail. BP and trace-one follow directly from partial transpose.
Absolute PPT gives the rearranged pairing b-B>=0 by selecting
unitary eigenbases and testing PT on Psi_m.

The separable cone is closed from compact normalized product
projectors, and its dual is exactly BP by linearity. A nonzero
BP witness cannot have zero trace: all product-basis diagonal
expectations nonnegative, and any product vector extends to a
product orthonormal basis; if trace zero they all vanish, and
separate polarization spans all product matrix elements. Thus
normalizing all witnesses to trace one is legitimate. Birkhoff
rearrangement gives min_U pair exactly b+sum_j g_j S_j(W),
so nonnegative all these witnesses is exactly AS by closed-cone
duality; this is not replacement by some necessary relaxation.

In central range, -S_j<=Tr(W_-)=(m-1-deficit)/2. For top and
bottom ranges use (1) and the number of selected eigenvalues,
subtracting exactly 1 in the bottom cumulative sum. Sum with
g_j>=0 gives B-L deficit/2+4m M sqrt(deficit). Completing the
square in sqrt(deficit) yields excess <=8m^2 M^2/L, for L>0.
No assumption on which eigenvectors maximize witness negativity,
no Hildebrand converse, no unproved finite-dimensional APPT=AS.

## Exponential tilting and exact constant

Permutation invariance allows working in the ordered chamber;
boundary ties have zero simplex measure. The affine coordinate
map z_j=j(x_j-x_(j+1)), z_D=D x_D is bijective onto the ordinary
simplex with constant Jacobian, since x_i=sum_(j>=i) z_j/j.
Independent standard exponentials normalized by their sum give
uniform simplex measure (Jacobian s^(D-1)). Homogeneity of both
cone properties and gap criteria allows unnormalized g_j=E_j/j,
b=E_D/D. Thus g independent with rates j, and b independent
rate D. L>0 a.s. because the central index range is nonempty.
Conditioning on g, necessary/sufficient thresholds give true
APPT/AS probability upper/lower bounds by exp(-D max(0,B)) and
exp(-D max(0,B+8m^2 M^2/L)), respectively. Negative tail h_j
does not invalidate either integral or require B>=0 everywhere.

The tilted g law is product exponentials with rates r_j:
top j<q: j(1+D/m), central: j+alpha D, tail: ell(D/m-1)>0.
The untruncated partition function Z_D is finite product j/r_j.
Changing measure gives exactly (10), with both loss exponents
nonnegative. For fixed m, under tilt, E L=sum central 1/(j+alpha D)
->log((1+alpha)/alpha)>0 by Riemann sum, Var L=O_m(1/D). There
are only finitely many m-dependent tail terms, each mean O_m(1/D)
and variance O_m(1/D^2). Hence E M^2=O_m(1/D^2), B=alpha L+o_P(1)
tends to positive limit, and D M^2/L=o_P(1).
Thus the bounded lower integrand tends to 1 in expectation.
Together with AS<=APPT<=Z_D this gives both ratios to Z_D->1.
No circular use of the asymptotics being proved.

CAS b>=alpha sum g_j gives exact product. Cancel central factors.
Top factor limit q/j, j=1..q-1 (empty when q=1); bottom p/ell,
ell=1..p-1. Therefore ratio Z_D/V_CAS tends to
q^(q-1)/(q-1)! times p^(p-1)/(p-1)! = q^q p^p/(q!p!).
Gamma product and Stirling prefactor sqrt(2*pi*alpha*(1+alpha)*D)
check exactly; this equals Tran's prior CAS prefactor
sqrt(pi*(m^2-1)*D/2). No mismatch of normalizations or m vs n.

## Optional direct rate strengthening

The same proof actually gives 1-V_AS/Z_D = O_m(1/D), and hence
AS/APPT=1-O_m(1/D), not just convergence. For large D, Chebyshev
gives P_tilt(L<ell_m/2)=O_m(1/D). The signed tail remainder
B-alpha L has mean O_m(1/D), variance O_m(1/D^2), so E B bounded
away from 0 and Var B=O_m(1/D); Chebyshev gives P_tilt(B<0)=O_m(1/D).
On their complement the loss exp exponent is 8m^2D M^2/L, and
1-exp(-x)<=x gives expected loss <=(16m^2/ell_m) D E M^2=O_m(1/D).
Adding the bad-event probabilities gives the claimed rate.
Finite top/bottom factor ratios to their limits are 1+O_m(1/D).
This optional extension follows from manuscript estimates, but is
not part of the audited sealed exact source unless separately
adopted. It does not transform the result into a finite equality.
