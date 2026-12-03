# Clarisse's Schmidt-2 white-noise bound: a complete mathematical proof candidate (3 Dec 2026)

**Scope and status.** This proves the entire k=2 instance of Clarisse's Conjecture II.1,
arXiv:quant-ph/0512012v1, §II.B p.5 (journal article, J. Phys. A 39 (2006), 4239,
DOI 10.1088/0305-4470/39/16/010), at its sharp endpoint: for every finite bipartite
complex system and density operator ρ, I+βρ has Schmidt number at most 2 for
−1 ≤ β ≤ 14. No assumption on the local dimensions, pure-state Schmidt spectrum,
or rank is imposed. This is **not** a proof of the all-k conjecture. The negative
interval follows from the prior Gurvits–Barnum theorem; the positive endpoint is
proved below. This dated manuscript is a mathematical proof candidate pending
independent audit and formalization. No priority or human peer review assertion.

## 1. Reduction and a sparse diagonal part

By spectral decomposition and convexity it suffices to prove the positive
endpoint for a unit pure state. In Schmidt bases it is
ψ=Σ_i a_i |ii>, a_i>0, Σ_i a_i²=1, after dropping zero amplitudes.
Put x_i=a_i². Extra identity entries outside the indicated square are sums of
product rays and can be inserted at the end.

Define F(α)=Σ_i αx_i/(1+2αx_i), α≥0. If F(14)≤1 choose α=14. Otherwise
F(1)<1 and strict monotonicity give a unique 1<α<14 with F(α)=1.

Whenever F(α)≤1, the real matrix M=I+αaaᵀ on the diagonal-correlated
subspace has a decomposition into rank-one projectors supported on at most
two coordinates. Indeed, with d_i=a_i/(1+2αx_i)>0,
M_ii d_i ≥ Σ_{j≠i} M_ij d_j:
the latter is αa_i Σ_{j≠i} x_j/(1+2αx_j) ≤
a_i(1−αx_i/(1+2αx_i))=M_ii d_i.
For each unordered pair choose the vector with coordinates
√(M_ij d_j/d_i), √(M_ij d_i/d_j) on i,j and zeros elsewhere.
Its projector supplies M_ij on the two offdiagonal entries; the above
inequality leaves a nonnegative diagonal residual. These vectors, embedded as
Σ_i v_i |ii>, have Schmidt rank at most two.

If α=14 the proof is complete by adding the offdiagonal identity entries.
Henceforth let b=14−α>0 and q=2/b>2/13.

## 2. Correlation formulation

For unit Bloch directions n_i∈S² choose unit qubit vectors φ_i with
projectors (I+n_i·σ)/2 (σ are the three Pauli matrices).
Then |<φ_i,φ_j>|²=(1+n_i·n_j)/2. The matrix
C_ij=√(b a_i a_j)<φ_i,φ_j> has rank≤2, diagonal √b a_i.
It represents a physical vector of Schmidt rank at most two.
Average its projector over local diagonal conjugate phases, roots of unity
of order four independently on the Schmidt indices. A matrix element between
(i,j),(k,l) survives exactly when the multisets {i,l}={j,k}; these are the
coherent diagonal block and the individual population terms. Consequently the
average has diagonal-correlated block b aaᵀ and offdiagonal populations |C_ij|².
A finite ensemble of directions meeting
    E(n_i·n_j) ≤ q/(a_i a_j) − 1  for i≠j                       (1)
thus supplies the remaining correlated block without exceeding any offdiagonal
identity population, since bq/2=1. Any leftover populations are nonnegative
product projectors.

Call an index active if some distinct j has a_i a_j>q. Inactive directions may
be independent mean-zero directions, independent also of the active ensemble;
all their cross correlations are zero, allowed by (1).

For at most 9 active indices, it suffices to find ANY real positive
semidefinite correlation matrix G (diagonal 1) with G_ij satisfying (1).
Indeed every real correlation matrix of size r≤9 is a finite convex
combination of ones of rank at most 3. Here is an elementary rank reduction,
not requiring an extreme-point theorem: for Gram vectors v_i spanning R^p
with p≥4, a nonzero symmetric T with v_iᵀ T v_i=0 exists as
p(p+1)/2≥10>r. It is indefinite because the v_i span and their T-forms vanish.
The matrices I+tT remain PSD on a closed interval about t=0 with two finite
endpoints where rank decreases. Write I as a convex combination of those
endpoints, obtaining two lower-rank correlations. Induction on p terminates
in rank≤3; their unit Gram vectors embed as Bloch directions.

## 3. Large active sets (r≥10)

Let a_1 be maximal, p=x_1. Every other active i has a_1a_i>q, so write
u_i=a_1a_i/q>1, w_i=1−1/u_i. Fix n_1=(0,0,1) and choose each active
tail independently with third component −w_i and with perpendicular
component of length √(1−w_i²) at a uniform azimuth (four equally weighted
directions suffice). Its correlation with n_1 is −w_i, exactly meeting (1).
For two distinct active tails correlations are w_i w_j. Inequality (1) becomes
    2u_i u_j−u_i−u_j+1 ≤ p/q.
Its left side is at most u_i²+u_j²−1, which is at most
p(1−p)/q²−r+2, since the other r−3 active tails have u_h>1. Finally
    p(1−p−q)/q² ≤ (1−q)²/(4q²) < 121/16 < 8 ≤ r−2.
Here q<1 (indeed q<1/2) follows from existence of an active pair and
a_i a_j≤1/2, while q>2/13. This proves (1).

## 4. A universal small-active-set correlation construction

Let R be either √(3/2) or √2, and for the active coordinates put
    r_i=min(R, √(q/x_i)), D_i=2−r_i², z_i=(R−r_i)/√(R²−1).
Set G=D+r rᵀ−11ᵀ, with D diagonal and 1 the all-ones vector.
Its diagonal is 1, and its offdiagonal is r_i r_j−1 ≤ q/(a_i a_j)−1.
The exact identity
    G=D−zzᵀ+(Rr−1)(Rr−1)ᵀ/(R²−1)
shows G≽0 if
    Σ_{i:D_i>0} z_i²/D_i ≤1.                               (2)
This is weighted Cauchy–Schwarz; for D_i=0, necessarily R=√2 and r_i=R,
so z_i=0 and no division by zero occurs.

The budget contribution h_R(q,x_i)=z_i²/D_i is zero for x_i≤q/R²
(including the singular zero-over-zero case only as the explicitly
defined zero contribution). For x_i>q/R² it is
    (R−√(q/x_i))²/[(R²−1)(2−q/x_i)].
All budget estimates below use at most the full mass Σx_i=1 and, where
specified, F(α)=1. They apply to any subset of active coordinates.
Inactive indices have already been handled independently.

### 4a. Case 1<α≤2

Choose R=√(3/2). For a contributing coordinate set
u=√((2q/3)/x), 0<u<1; let s=4α/[3(14−α)], T=α−1.
Then
    h=6(1−u)²/(4−3u²),
    g=2α²x²/[T(1+2αx)]=2s²/[T u²(u²+2s)].
We claim h≤g pointwise. For fixed u∈[0,1],
    s²/[T(u²+2s)] ≥ (4/81)/(u²+4/9).
To see this, multiply numerator of the difference (with denominators
positive) by 81·3(14−α)²/4. The result is
    (2−α)[8α(7−α)+(3α²−189α+294)u²].
The bracket is affine in u²; at u²=0 it equals 8α(7−α)>0,
at 1 it equals 294−133α−5α²≥8. Thus it is nonnegative.
It now suffices to compare at α=2, s=2/9, T=1. The numerator for h≤g
is exactly
    (4/81)(4−3u²)−3u²(u²+4/9)(1−u)²
    =−(3u−2)²[3u²(3u−1)²−12u−4]/81 ≥0.
Indeed |3u−1|≤2, so the square-bracket is at most
12u²−12u−4≤−4. The comparison proves h≤g, also trivially at
noncontributing coordinates where h=0.
Lastly Σ_i g_i=(α−F(α))/(α−1)=1, proving (2).

### 4b. Case α≥2, hence q≥1/6

This case uses no further F constraint. We give two tangent bounds.

For R=√(3/2), at a contributing coordinate x>2q/3≥1/9 write
t=√x. The function h_R(q,x) is nonincreasing in q (in the displayed
formula for h in 4a it is decreasing in u∈[0,1]). Therefore
    h_R(q,x) ≤ h_R(1/6,x) ≤ (3/2)x−1/8.                     (3)
The second inequality is exact: multiply the difference RHS−h by
4−1/(3t²)>0. The result is
    (2t−1)²(12t²+12t−5)/(8t²) ≥0
for t≥1/3.

For R=√2, at a contributing coordinate x>q/2≥1/12,
h=(√2−√(q/x))/(√2+√(q/x)) decreases in q; put t=√(12x).
Thus
    h_R(q,x) ≤ (t−1)/(t+1) ≤ (2/3)x+1/9.                   (4)
Multiplication of the second difference by 18(t+1) gives
(t−2)²(t+5)≥0.

Let r' be the number of active coordinates with x>q/2.
If r'≤3, choose R=√2. By (4) the budget is ≤2/3+r'/9≤1.
If r'≥4, choose R=√(3/2). Let r be the number with x>2q/3.
If r≥4, (3) bounds the budget by 3/2−r/8≤1.
Otherwise there are at least 4−r other active coordinates of mass
>q/2≥1/12. The sum of the contributing masses is at most
1−(4−r)/12. By (3) the budget is at most
    (3/2)[1−(4−r)/12]−r/8=1.
This also covers an empty contributing set.
Thus (2) always holds.

## 5. Conclusion and sharpness

Sections 3–4 give finite Bloch correlation ensemble (1) for every q
arising in §1. Combining its twirled rank-two projectors with the sparse
diagonal decomposition and the nonnegative leftover identity populations
gives I+14|ψ><ψ| as a finite sum of rank≤2 projectors. Positive
β≤14 follows by convexity with I. Arbitrary density matrices follow by
spectral decomposition. For −1≤β≤0, ||βρ||_F≤1 since ρ is PSD trace-one;
the prior Gurvits–Barnum Frobenius ball is separable.

The uniform 4-level pure state in a 4×4 local subspace demonstrates
sharpness: every rank≤2 unit matrix vector has squared overlap with the
normalized maximally entangled vector at most 2/4=1/2, by singular-value
Cauchy–Schwarz. Therefore W=I_{4×4}−2|Φ_4><Φ_4| is 2-block-positive.
Tr W=16−2=14 and <Φ_4,WΦ_4>=−1, so Tr[W(I+βP)]=14−β<0
for β>14. No better dimension-free endpoint can hold.

As Clarisse noted, the result would imply the following exact sufficient
one-copy distillability criterion: if a density matrix partial transpose has
an eigenvalue λ<−1/14, use X=I+14|ψ><ψ| of Schmidt number≤2 with that
eigenvector. Then Tr(X ρ^Γ)=1+14λ<0, forcing at least one Schmidt-rank≤2
vector with negative quadratic form. At equality λ=−1/14 this particular
strict test gives zero, so we claim only the strict version unless a
separate equality argument is supplied.

Source: L. Clarisse, https://arxiv.org/abs/quant-ph/0512012 ;
Gurvits–Barnum, https://arxiv.org/abs/quant-ph/0204159 (negative radius).
No claims beyond the k=2 branch. Actual full all-k Clarisse remains open.

