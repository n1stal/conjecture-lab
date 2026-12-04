# Exact coefficient-space classification and phase-space topology mismatch

Private mathematical supplement to the complete Appendix B disproof.
Neither this broader classification nor norm estimates have been formally
verified. No separate novelty or filing claim.

## Full classification on a separated-packet subspace

Fix actual real compact smooth orthonormal waves f_i with the disjoint
unordered-pair position strips of PROOF-AND-SOURCE.md. Let A=(a_ij) be an
arbitrary Hermitian matrix of trace one on their span, and
F_A=Σ_ij a_ij W_ij its actual real Weyl function. The exact cross
interference identity, with no positivity premise on A, gives

  F_A*F_A − 2π L₂[F_A²]
    = 2π L₂[ Σ_ijkl (a_ij a_kl − a_kj a_il) W_kj W_il ].

The reindexed second coefficient is valid because swapping the first
indices i,k permutes the fourfold finite sum. By actual strip orthogonality,
a nonzero product W_kj W_il requires either k=i,j=l or k=l,j=i.
The first case contributes zero coefficient difference. The second, excluding
the already-counted diagonal case, contributes

  (a_ii a_kk−a_ki a_ik) W_ki W_ik
    = (a_ii a_kk−|a_ik|²)|W_ik|².

Each unordered off-diagonal pair occurs twice. Consequently the **exact
pointwise defect formula** is

  F_A*F_A − 2π L₂[F_A²]
    = 4π L₂[ Σ_{i<j}(a_ii a_jj−|a_ij|²)|W_ij|² ].        (C1)

Different summands have disjoint position supports (including after L₂).
Each W_ij is nonzero, by Weyl Fourier inversion and the nonzero product
kernel f_i(u)f_j(v). Therefore the inner identity holds if and only if
every 2×2 principal minor of A vanishes:

  |a_ij|²=a_ii a_jj     for every i≠j.

Trace one implies at least one strictly positive diagonal entry. The above
identities then imply all diagonals are nonnegative, and every zero-diagonal
row/column vanishes. Writing a_ii=c_i² (c_i≥0), all active solutions are thus

  A=diag(c) S diag(c),  Σ_i c_i²=1,

where S is Hermitian, S_ii=1, and each active S_ij is a complex unit phase.
There is no positivity requirement on those phases. Conversely every such
matrix satisfies (C1) exactly. In particular all real symmetric ±1 matrices
with unit diagonal, with arbitrary nonnegative weights c_i, are solutions.
For those real signs the pointwise square is also exactly the pure-state
square corresponding to ψ=Σ_i c_i f_i. For general complex phases that extra
square ambiguity need not hold.

A solution A is positive if and only if on its nonzero diagonal support
S_ij=u_i conjugate(u_j) for some unit complex u_i, equivalently every phase
triangle has consistent product S_ij S_jk S_ki=1. Indeed positivity makes
A a Gram matrix; equality in the magnitude Cauchy–Schwarz inequality for
every pair implies all nonzero Gram vectors are collinear, hence rank one.
Conversely consistent triangle phases factor by choosing a common anchor,
giving a positive rank-one matrix. This explains the nonphysicality as
frustration of phase cycles, undetected by the inner equation. Rank three
is the smallest possible nonphysical solution, as separately proved from
trace/purity in MOMENTS-AND-FINITE-FOCK.md.

The actual matrix classification is confined to these separated-packet
subspaces. It is not asserted as a classification of all Weyl functions
satisfying the equation.

## Arbitrarily severe negativity arbitrarily close to a pure Wigner function

Let n=4^r→∞ be the size of a nondegenerate symplectic Hadamard sign block S_n
from the main proof. Add one extra main packet f_0 and use n identical-shape
far translates f_1,...,f_n. Centers can be spaced by the same base-three
construction, with all unordered-pair strips disjoint. Set

  c_0²=1−ε,   c_i²=ε/n (i≥1),

where 0<ε<1. Extend S_n to a Hermitian real sign matrix S of size n+1 by
putting diagonal and main/far signs all +1. Put A=diag(c) S diag(c).
By (C1) the actual real normalized F_A satisfies the inner identity exactly.

Let P be the orthogonal projection onto the far packets. The compressed
operator PAP=(ε/n)S_n has trace norm ε√n. Compression is trace-norm
contractive, so

  ||A||_1≥ε√n,     negative mass(A)=(||A||_1−1)/2.

Yet the Hilbert–Schmidt distance from the main pure state
A_0=|f_0><f_0| is exactly

  ||A−A_0||_2² = Tr A²+1−2a_00 = 2ε.

Moyal's exact isometry gives the corresponding Wigner L² distance
sqrt(ε/π); this tends to zero when ε→0.

More generally, for every 1≤p<∞ the L^p norm of each complex cross kernel
W_ij is the same as that of the main base kernel. Indeed direct substitution
in its integral gives

  W_ij(x,p')=exp(−i p'(q_i−q_j))
             W_{00}(x−(q_i+q_j)/2,p'),

if the base packet is centered at zero. A change of common origin only
translates the formula. The same holds in the sign-reversed convention.
For a full real off-diagonal strip, the norm of W_ij+W_ji is at most twice
that fixed kernel norm. By the disjoint unordered-pair supports, summing
the pth power over strips, there is a finite constant C_p depending only
on the normalized bump and p such that

  ||F_A−W_{00}||_p^p
     ≤ C_p [ ε^p + ε^{p/2} n^(1−p/2) + ε^p n^(2−p) ].     (C2)

The three terms account respectively for the changed main diagonal,
the n main/far off-diagonal strips, and all far unordered strips.
For p=∞ the same disjointness gives

  ||F_A−W_{00}||_∞ ≤ C∞ max(ε, sqrt(ε/n), ε/n).

Fix any p>4/3. Choose a real a with max(0,2/p−1)<a<1/2
(for p=∞, simply 0<a<1/2), and put ε=n^(−a). The RHS of (C2) tends to zero,
as does the sup norm, while ε√n→∞. Thus functions with the exact inner
identity can approach a fixed actual compact-packet pure-state Wigner
function simultaneously in L^p and L∞ while their operator trace
negativity diverges.

By taking normalized compact smooth cutoff approximations to the Gaussian
wave in Schwartz topology one can instead approach its pure Gaussian
Wigner function: for each cutoff base choose n sufficiently large to
make (C2) small and ε√n arbitrarily large, then diagonalize the two
limits. The required packet centers are rescaled to retain separate
strips for the growing cutoff radius. This is a stronger obstruction
than an approximate equation, and makes no empirical or numerical claim.

No universal lower-p statement is made. The threshold p>4/3 arises from
this explicit equal-weight far-block construction, not from a claimed
optimality theorem over all possible continuous phase functions.
