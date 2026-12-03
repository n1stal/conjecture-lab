# Exact Rains equality and nonadditivity classification for cross states

2026-12-03, 22:17 UTC. Mathematical companion to the independently
audited all-profile cross-state operational theorem. **New proof,
not yet independently audited or Lean verified.** No external
claim or separate filing. All logarithms are natural. The Rains
bound's general nonadditivity is already known: Wang--Duan,
*Phys. Rev. A* **95**, 062322 (2017), arXiv:1605.00348.
This companion gives an all-profile classification for the
specific family in the main notebook, not a new disproof of the
old general conjecture. Wang--Duan, *PRL* **119**, 180506 (2017),
arXiv:1606.09421v3, treated the rank-two antisymmetric cross
family and several asymmetric examples; their stronger exact
prior results must be retained. A preliminary primary-source
search did not locate the classification below; comprehensive
priority is not yet established.

## 1. Statement

Use precisely the state, probabilities, root S and s_i,
residuals A_i and B_i, rate D, and weighted-binary-entropy cost
C from MATHEMATICAL-PROOF.md. In particular

    rho = sum_i |xi_i><xi_i|,
    xi_i = sqrt(alpha_i)|f,i> + sqrt(beta_i)|i,f>,
    sum_i(alpha_i+beta_i)=1.

An active index has alpha_i beta_i>0. In the entangled case

    S=sum_i s_i>0,
    S s_i = A_i B_i,
    A_i=alpha_i-s_i, B_i=beta_i-s_i,
    D=sum_i [alpha_i ln(alpha_i/A_i)+beta_i ln(beta_i/B_i)],
    C=sum_i J(alpha_i+beta_i,beta_i),
    J(n,k)=n ln n-k ln k-(n-k) ln(n-k).

Zero-probability terms are zero. D=0 when there is no active
index. The audited operational theorem and its relative-entropy
companion give E_D,PPT=R^infinity=D and E_C,PPT=E_C,LOCC=
E_R^PPT(rho^tensor N)/N=E_R^SEP(rho^tensor N)/N=C
at every positive integer N for the relative entropies.

**Theorem.**

1. The single-copy Umegaki Rains bound R(rho) equals R^infinity
   if and only if **either there is at most one active index,
   or every active index is balanced** (alpha_i=beta_i).
   In these cases R(rho^tensor N)=N D for every N.
   Otherwise R(rho)>D, so the Rains bound is strictly
   nonadditive on tensor powers of this very state.
2. For active i put

       g_i=sqrt(alpha_i beta_i) *
           (ln alpha_i-ln beta_i)/(alpha_i-beta_i)

   with g_i=1 at equality, and put g_i=0 at inactive indices.
   Then **R(rho)=C if and only if sum_i g_i^2 <= 1**.
   In particular all profiles with >=2 active indices and
   sum_i g_i^2<=1 have R(rho)=C>R^infinity(rho)=D:
   the one-copy Rains optimization is exactly the PPT and
   separable relative entropy, but its regularization drops.
   If sum g_i^2>1, R(rho)<C.

No claim is made about the one-copy Rains value in the remaining
strict intermediate region; both equality classifications are
complete. Nonadditivity here means R(rho^tensor N)<N R(rho)
for some finite N, not necessarily already N=2. The earlier
bound R(rho^tensor N)<=N D+2m ln(N+1) gives an explicit finite
nonadditivity threshold whenever R(rho)-D>0.

## 2. Exact physical reduction of the Rains optimizer

Recall R(rho)=inf D(rho||sigma), sigma>=0, ||sigma^Gamma||_1<=1.
The feasible set is compact: trace(sigma)=trace(sigma^Gamma)
<=||sigma^Gamma||_1<=1, and partial transpose and the trace norm
are continuous. The extended objective is lower semicontinuous,
as is seen by replacing ln sigma by ln(sigma+epsilon I) and
taking the increasing supremum as epsilon decreases to zero.
It is finite at the diagonal comparator tau below. Hence a
minimizer exists, and it has finite objective.

Twirl with common diagonal local unitary D_theta tensor D_theta,
with flag phase zero and independent label phases. The target is
invariant, the Rains set is invariant and convex, and Umegaki
relative entropy is monotone under this channel. A twirled
comparator has separate 2-by-2 blocks on
span{|f,i>,|i,f>} and separate other sectors. Write the cross
blocks as

       sigma_i = [[x_i,z_i],[conj(z_i),y_i]], z_i complex,
       x_i,y_i>=0, |z_i|^2<=x_i y_i.

The total trace on the cross support is sum(x_i+y_i).
The partial transpose has offdiagonal star entries between
|f,f> and |i,i> equal to z_i and conj(z_i). The dual Hermitian
operator equal to identity on the cross support and equal to
the sign of this star on the disjoint flag/diagonal space has
operator norm at most one. Its trace against sigma^Gamma is
exactly sum(x_i+y_i)+2 sqrt(sum |z_i|^2), regardless of the
other sectors. The Rains constraint therefore implies

       sum_i(x_i+y_i)+2||z||_2 <= 1.                 (1)

Deleting all other sectors does not change
Tr rho ln sigma (block diagonality), and preserves feasibility:
the partial transpose of the resulting cross-only comparator
is a nonnegative diagonal cross block plus the star with
nonzero eigenvalues +/-||z||_2. Thus its partial-transpose
trace norm is exactly the left side of (1).

For an inactive but occupied branch, the target is just one
basis vector. For example alpha_i>0, beta_i=0,
<fi|ln sigma_i|fi><=ln x_i by scalar Jensen in an eigenbasis.
Replacing that block by x_i |fi><fi| does not worsen the
objective and decreases the left side of (1). Empty branches
are omitted. We can therefore restrict the optimization to
active 2-by-2 blocks and inactive occupied one-dimensional
blocks, with (1). In active branches both diagonal entries
are strictly positive for a finite objective, since support
containment is required. Phases of z may be retained; type
compression below uses only |z_i|, not an artificial real
surrogate. For the real-perturbation proof in Sec. 5 use
Re z_i (the appropriate derivative). All these reductions
apply to an actual optimal comparator and preserve attainment.

## 3. A repeated-type lower bound on the one-copy objective

Fix any such comparator sigma with finite D(rho||sigma).
Write z_i>=0 for its absolute offdiagonal magnitude in this
section. On N copies perform the local type pinching used in
the main proof. Each local type records how many copies of
each nonflag i appear at Alice and Bob. The cross label word
f=(i_1,...,i_N) is a separate orthogonal block already for
both states. Inside a fixed label word and two local types,
each allowed orientation word has the same amplitude in the
target and therefore the target block is rank one, on the
uniform orientation vector.

Write l_i=number of |f,i> occurrences, k_i=number of |i,f>
occurrences in this block. The target's nonzero eigenvalue is

       L_rho = prod_i alpha_i^l_i beta_i^k_i
                         binom(l_i+k_i,k_i).

The corresponding uniform vector is an eigenvector of the
pinched comparator, with eigenvalue

       L_sigma = prod_i sum_{j=0}^{min(l_i,k_i)}
             binom(l_i,j)binom(k_i,j) x_i^(l_i-j)
                    y_i^(k_i-j) z_i^(2j).         (2)

Indeed a row of the block is indexed by an orientation word.
A column with the same counts is obtained by flipping j
positions in each of the two orientation classes for each i.
Its entry is exactly the term without binomial factors. The
complex phases cancel because each j forward flip is matched
by j reverse flips. Thus all row sums are (2), proving the
claimed eigenvalue, not just a lower bound on an expectation.
Types of zero target mass are omitted; support containment
ensures L_sigma>0 at every retained block. Inactive occupied
labels have only one physically occupied orientation.

The pinched target commutes with the comparator on its
support. Consequently its relative entropy is the expectation
of ln(L_rho/L_sigma) under the target's joint label/type
probability distribution. By data processing of relative
entropy under the pinching,

       N D(rho||sigma) >= E_target [ln(L_rho/L_sigma)].

This extends to subnormalized sigma by normalizing and adding
the scalar negative log trace.

For nonnegative u,v define

  F_sigma(u,v) =
    max_{0<=r_i<=min(u_i,v_i)}
      sum_i [ J(u_i,r_i)+J(v_i,r_i)
              +(u_i-r_i)ln x_i+(v_i-r_i)ln y_i
              +2r_i ln z_i ].                     (3)

At inactive occupied labels the term is simply u_i ln x_i or
v_i ln y_i (the other empirical count is identically zero).
For active z_i=0, only r_i=0 contributes a finite term.
The standard binomial upper estimate
binom(n,j)<=exp J(n,j) applied to each term in (2) gives

       ln L_sigma <= N F_sigma(l/N,k/N)+m ln(N+1).

The lower binomial estimate
binom(n,j)>=exp J(n,j)/(n+1) gives

       ln L_rho >= N sum_i
          [(l_i/N)ln alpha_i+(k_i/N)ln beta_i+
              J((l_i+k_i)/N,k_i/N)] - m ln(N+1),

since actual l_i+k_i<=N. These estimates include endpoints;
ln zero is used only with coefficient identically zero there.
For fixed sigma, the normalized function (3) is continuous
and bounded on the compact empirical-probability domain:
at each z_i>0 substitute r_i=t min(u_i,v_i), t in [0,1],
and use uniform continuity of the maximand over t. At z_i=0
it is the affine function with r_i=0. Zero target categories
never occur and can be deleted. The label/type probabilities
are induced by the diagonal iid outcome law with probabilities
alpha_i,beta_i, so empirical counts converge in probability
to alpha_i,beta_i. Taking expectations and N tending to
infinity gives the rigorous lower bound

  D(rho||sigma) >=
      sum_i [alpha_i ln alpha_i+beta_i ln beta_i]+C
                         - F_sigma(alpha,beta).   (4)

We need only this inequality, not any assumed equality of the
single-copy Rains problem with the asymptotic type expression.

## 4. Supporting tangent at the positive tilt; strict Rains gap

Suppose there are active indices. For active i set

     t_i=alpha_i beta_i/(alpha_i+beta_i),
     Z_i=sqrt(A_i B_i)=sqrt(S s_i)>0.

The candidate comparator uses x_i=A_i, y_i=B_i, z_i=Z_i,
and in inactive occupied branches simply the original single
probability. It has (1) at equality, since sum A+B=1-2S
and ||Z||_2=S. It may **not be valid as a finite single-copy
relative-entropy comparator**: that is precisely why the
argument below produces strictness. It is a point of the
auxiliary scalar optimization (3), which is enough for a
supporting tangent.

For active i, with r_i variable, its maximand in (3) is

  alpha_i ln alpha_i+beta_i ln beta_i
  +(alpha_i-r_i)ln[x_i/(alpha_i-r_i)]
  +(beta_i-r_i)ln[y_i/(beta_i-r_i)]
  +2r_i ln[z_i/r_i].

The perspective u ln(v/u) is jointly concave on positive
u,v, with the usual finite/infinite extension at zero. Its
tangent inequality at u0,v0>0 is

     u ln(v/u) <= u ln(v0/u0)-u+(u0/v0)v,

by ln x<=x-1. The inequality also holds at u=0 and v=0
with those extended conventions. This supplies the global
joint supporting tangent directly, including boundary
competitors, rather than needing an assumption of a smooth
optimum over the PSD boundary.

At the candidate (r_i=t_i, x=A_i,y=B_i,z=Z_i), the
derivative in r_i is zero:

    ln((alpha_i-t_i)(beta_i-t_i)/t_i^2)
                  +ln(Z_i^2/(A_i B_i))=0.

The derivatives in x,y,z are respectively
(alpha_i-t_i)/A_i, (beta_i-t_i)/B_i, 2t_i/Z_i.
Put

       mu_i = (t_i-s_i)/(A_i B_i).

From S>=s_i and the root equation, t_i>=s_i, with strict
inequality for **every active i when another active j exists**:
indeed (alpha_i+beta_i)s_i = alpha_i beta_i+s_i^2-S s_i.
Equivalently mu_i>=0 and all active mu_i>0 in the multi-active
case. Algebra gives the exact derivative decomposition

    (alpha_i-t_i)/A_i = 1-mu_i B_i,
    (beta_i-t_i)/B_i = 1-mu_i A_i,
    2 t_i/Z_i = 2 Z_i/S + 2 mu_i Z_i.

For inactive occupied labels the derivative in their single
positive diagonal entry is one. Therefore the supporting
tangent, summed over all labels, gives for every feasible
r_i and sigma

 F(r,x,y,z)-F(t,A,B,Z)
   <= [sum_i(x_i+y_i-A_i-B_i)+
               2 <Z,z-Z>/S]
      - sum_active mu_i [B_i x_i+A_i y_i-2 Z_i z_i].
                                                        (5)

The square bracket on the first line is the linearization
at the nonzero vector Z of the convex constraint (1).
Because ||Z||=S, the norm's supporting inequality makes
that bracket <= (sum x+y+2||z||)-1<=0. For each active
i the second bracket is nonnegative, since z_i<=sqrt(x_i y_i)
and it is bounded below by

        (sqrt(B_i x_i)-sqrt(A_i y_i))^2 >=0.

This proves the global tangent maximum and substantially more:
the difference on the right is uniformly strictly negative
for any fixed comparator with some positive mu_i and positive
bracket.

At r=t, J(alpha_i,t_i)+J(beta_i,t_i)=J(alpha_i+beta_i,beta_i);
this follows by t=alpha beta/(alpha+beta),
alpha-t=alpha^2/(alpha+beta), beta-t=beta^2/(alpha+beta),
and expanding all logs. Since Z_i^2=A_i B_i, the other log
terms add to alpha_i ln A_i+beta_i ln B_i. Thus

       F(t,A,B,Z)=C+sum_i(alpha_i ln A_i+beta_i ln B_i).

Combining (4),(5) yields the quantitative one-copy lower bound

    D(rho||sigma) >= D +
        sum_active mu_i [B_i x_i+A_i y_i-2Z_i|z_i|].   (6)

If at least two active indices exist and at least one, say i,
is unbalanced alpha_i!=beta_i, then mu_i>0. The bracket
cannot vanish for any finite-objective comparator. Vanishing
forces |z_i|=sqrt(x_i y_i) and x_i/y_i=A_i/B_i, hence sigma_i
has rank one. Its support would have to contain the original
target ray, forcing x_i/y_i=alpha_i/beta_i (and aligned
phase). But

    (alpha_i-s_i)/(beta_i-s_i)=alpha_i/beta_i

with s_i>0 is equivalent to alpha_i=beta_i, a contradiction.
Thus the bracket is strictly positive. Apply (6) to a finite
Rains minimizer from Sec. 2 to conclude R(rho)>D.

In the remaining cases:
- No active indices: the state is visibly separable.
- Exactly one active index: D=C by the scalar root equation
  S=s_i=t_i. The feasible diagonal comparator tau gives
  R<=C, while R>=R^infinity=D.
- Every active index balanced: the tilted rank-one comparator
  genuinely shares every occupied target ray, including
  inactive single orientations. Its relative entropy is
  exactly D (blockwise scalar ratio) and its PT trace norm
  is one. Hence R=D. Its tensor powers give R_N<=N D;
  the regularized value and subadditivity imply R_N>=N D
  for every N (otherwise use multiples of that N).

This completes the exact one-copy vs regularized
classification.

## 5. Exact equality of single-copy Rains and cost C

The diagonal comparator

       tau = sum_i alpha_i |f,i><f,i|+
                        beta_i |i,f><i,f|

is separable, normalized and has Rains norm one. Its relative
entropy from rho is C. Work in the physically reduced cross
block space from Sec. 2; tau is positive definite there
(active 2-by-2 blocks both positive, inactive one-dimensional
blocks positive), and the function f(sigma)=D(rho||sigma)
is convex and differentiable in a neighborhood of tau.
The derivative of the matrix logarithm at a positive diagonal
matrix has offdiagonal coefficient

       (ln alpha-ln beta)/(alpha-beta),

with limit 1/alpha at equality. This follows directly from
spectral divided differences, or by differentiating the
resolvent integral for ln. The diagonal coefficient is
1/alpha or 1/beta. Thus at tau the objective derivative in
diagonal variables is -1 for every occupied orientation;
in the real part of z_i it is -2g_i, and in the imaginary
part it is zero. The global convex supporting inequality is

    D(rho||sigma) >=
        C+1-sum_i(x_i+y_i)-2 sum_i g_i Re(z_i).       (7)

For singular feasible sigma, extend this by approaching
along tau+theta(sigma-tau) and using the extended log
objective, or directly convexity on the line with
initial derivative at theta=0. If ||g||_2<=1, the
Cauchy--Schwarz bound and (1) make the right side at least C.
The diagonal comparator attains C, proving equality.

Conversely if ||g||_2>1, let H have zero diagonal and
positive real offdiagonal g_i in every active block,
zero otherwise. For sufficiently small epsilon>0 all
occupied blocks of tau+epsilon H are positive: the active
determinants are alpha_i beta_i-epsilon^2 g_i^2>0 for
finitely many active indices, and the others are unchanged.
The exact Rains norm is 1+2 epsilon||g||. Thus

    sigma(epsilon) = (tau+epsilon H)/(1+2 epsilon||g||)

is feasible. The right derivative of its relative entropy
at epsilon=0 is

        -2||g||^2 + 2||g|| < 0,

using the logarithm derivative above and
-D(rho||c sigma)+D(rho||sigma)=ln c. Hence some feasible
comparator gives strictly smaller relative entropy than C.
This proves the second iff.

For an explicit analytic infinite region, take two active
equal-total-weight branches with alpha/beta=256 (e.g.
alpha_i=128/257, beta_i=1/514 for i=1,2). Then

     g_i=16 ln(256)/255=128 ln(2)/255<128/255,

and 2(128/255)^2<1. Both branches are unbalanced, so
R_1=C>D=R^infinity, with all values except the intermediate
region given by the exact scalar formula. This is only an
illustration of the general equality classification.

## 6. Scope and sources

- Wang--Duan 2017, arXiv:1605.00348
  https://arxiv.org/abs/1605.00348: general Rains
  nonadditivity is prior, including explicit two-qubit cases.
- Wang--Duan 2017, arXiv:1606.09421v3
  https://arxiv.org/abs/1606.09421: rank-two 3x3
  antisymmetric states and asymmetric cross examples;
  exact cost and earlier strict gaps there are prior.
- Girard--Gour--Friedland, arXiv:1402.0034
  https://arxiv.org/abs/1402.0034: general supporting
  hyperplane approach to relative entropy and Rains membership.
  The convex derivative argument in Sec. 5 uses their
  standard kind of reasoning; the family-specific scalar
  criterion and repeated-type equality rigidity above are
  the new candidate contributions.
- Lami, arXiv:2610.12454
  https://arxiv.org/abs/2610.12454: the Rains regularization
  is not generally a tight PPT distillation rate. The
  exact equality here is only for the cross-state family.
- The new 17-module operational Lean draft does **not**
  yet formalize this separate Umegaki entropy argument,
  and is itself awaiting first kernel replay. Keep this
  companion mathematical-only until independently audited.
