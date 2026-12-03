# Exact finite-blocklength completely PPT-preserving-assisted communication over symmetric platypus channels

3 December 2026 UTC. Complete mathematical candidate, with independent
verification pending at this checkpoint. The theorem concerns completely
PPT-preserving assistance, not ordinary unassisted quantum communication
or LOCC-only assistance. The unrestricted spin-alignment conjecture and
unassisted platypus capacity remain open. No priority claim or public filing.

## Problem and source model

The family M_{m+1}, m≥1, of Leditzky–Leung–Siddhu–Smith–Smolin,
arXiv:2202.08380v2, Eq(120), is the channel M(X)=Tr_E VXV* with

 V|f>=m^{-1/2} Σ_{i=1}^m |i>_B|i>_E,
 V|i>=|f>_B|i>_E.

Input/output dimensions m+1 and environment dimension m. The m=2
member is the symmetric qutrit platypus. We use the standard adaptive
completely PPT-preserving assistance model of Berta–Wilde,
arXiv:1709.04907 (NJP 20, 2018), namely Alice and Bob may start from
PPT states and interleave arbitrarily many CPTP operations Λ for which
Γ_out∘Λ∘Γ_in is completely positive (Γ transposes Bob's registers).
Each actual forward channel use transfers one (m+1)-dimensional
Alice input register to Bob via M. Arbitrary local ancillas, classical
communication, and final discarding are included. This is stronger
than LOCC, with no pre-shared NPT state. See also Rains, IEEE TIT
47 (2001), 2921–2933, and Leung–Matthews arXiv:1406.7142 for the
PPT-preserving fidelity/distillation framework.

Let F_r(K) be the optimal final overlap Tr(Φ_K ρ) with the normalized
maximally entangled K×K projector Φ_K over all protocols with r uses,
for integers r≥1 and K≥1. Then precisely

        F_r(K) = min{1,(1+1/√m)^r/K}.                         (1)

In particular the largest exact transmitted quantum dimension (or
exact entanglement-generation Schmidt dimension) is

        K_r=floor((1+1/√m)^r),

and the completely PPT-preserving-assisted quantum capacity, its
zero-error capacity and its strong-converse asymptotic threshold all
equal log₂(1+1/√m). This uses the standard identification of
entanglement transmission by teleportation under free classical
communication; the finite-block overlap notion is stated explicitly.
No LOCC-only distillation claim is implied.

## 1. A direct all-reference transposition bound

The original paper Theorem 3 and Theorem 4 gives the transposition
upper ln(1+1/√m). We also give a simple decomposition proving the
specific Hermitian trace-norm bound needed for arbitrary adaptive
PPT-assisted protocols without invoking diamond-norm machinery.

Write T for the transpose on a single local output register. Let
Z=P_f−Σ_i P_i (Hermitian unitary), and

   D(X)= (X_ff/m) Σ_i P_i + (Σ_i X_ii) P_f,
   P(X)=D(X)+(1/(2√m))X,
   Q(X)=(1/(2√m))ZXZ.

D is a trace-preserving completely positive measure-and-prepare map;
P,Q are completely positive and their trace scalings sum to
C:=1+1/√m. Direct entry evaluation of the actual M via V gives

   (T∘M)(X)=D(X)+(X−ZXZ)/(2√m)=P(X)−Q(X).                  (2)

For clarity, the offdiagonal flag-label entries of M(X) are
M(X)_{i f}=X_{f i}/√m and M(X)_{f i}=X_{i f}/√m, exactly swapped
by T. All label-label offdiagonals vanish; the diagonal is D(X).
On any finite reference R, decompose an arbitrary Hermitian H=A−B
with A,B≥0 (spectral positive/negative parts); choose A,B with
Tr(A+B)=||H||_1. By (2),

 (id_R⊗T∘M)(H) = (id⊗P)(A)+(id⊗Q)(B)
                      −[(id⊗P)(B)+(id⊗Q)(A)].

Both bracketed positive parts have total trace sum C||H||_1.
Therefore ||(id_R⊗T∘M)(H)||_1≤C||H||_1. This also directly
works with any existing positive-decomposition budget ≥||H||_1.

In an adaptive protocol, partial transpose of the new Alice:Bob
cut after one send is exactly id on old reference registers plus
T∘M applied to the old-cut partially transposed matrix (up to wire
reordering). This is because old-Bob transpose commutes with local
channel on the sent Alice input; newly transferred output is transposed.
Thus the norm of the partial transpose multiplies by at most C per use.
A completely PPT-preserving CPTP operation has Γ_out Λ Γ_in also
trace preserving, and positive maps that are TP contract trace norm on
Hermitian matrices by applying them to a positive decomposition.
Starting PPT means initial norm one. Hence any final state satisfies

  ||ρ^Γ||_1≤C^r.

Since Φ_K^Γ=F_swap/K and ||F_swap||∞=1, it follows that

  Tr Φ_Kρ=(1/K)Tr F_swap ρ^Γ≤C^r/K,

as well as ordinary fidelity≤1. This proves the converse in (1),
for arbitrary adaptive assistance, not merely parallel codes.

## 2. Explicit physical channel output

Alice prepares the unit vector on her reference R and input A

 χ=|f,f>/√2 + (2m)^(−1/2) Σ_i |i,i>.

Applying M to A produces exactly ω=P_S/m across R:B, where

 v_i=(|f,i>+|i,f>)/√2,    P_S=Σ_i P_{v_i}.

Indeed the orthogonal environment-i component is v_i/√m.
Use r copies gives exactly ω^⊗r. The following physical effect on
one copy will be the distillation test:

 P_cross=Σ_i(P_{|f,i>}+P_{|i,f>}),
 K_cross=Σ_i(|f,i><i,f|+|i,f><f,i|),
 κ=C^(−1),      W=κ(P_cross+K_cross/√m).

On v_i, W has eigenvalue κ(1+1/√m)=1. On the antisymmetric
u_i=(|f,i>−|i,f>)/√2 it has eigenvalue κ(1−1/√m) between 0 and1,
and is zero on the complement. Thus 0≤P_S≤W≤I and Tr Wω=1.
Moreover Ω=m^(−1/2)Σ_i|i,i> is unit, orthogonal to |ff> and to the
cross span. Hence

 W^Γ=κ[P_cross+|ff><Ω|+|Ω><ff|],
 ||W^Γ||∞=κ.

This uses disjoint support blocks; no numerical estimate. Tensoring
and grouping reference/Bob factors gives 0≤W^⊗r≤I,
Tr(W^⊗r ω^⊗r)=1, and ||(W^⊗r)^Γ||∞=κ^r.

## 3. Exact completely PPT-preserving distillation and achievability

For K=1 the statement is immediate (trivial output). For K≥2 put
f=min{1,C^r/K}, Q_test=f W^⊗r. This is a genuine two-outcome
measurement effect, and (f κ^r) ≤1/K, so

       0≤Q_test≤I,     −I/K≤Q_test^Γ≤I/K.

Define the linear map on the actual bipartite input and K×K output

 Λ(X)=Tr(Q_test X) Φ_K
           + Tr((I−Q_test)X) (I−Φ_K)/(K²−1).               (3)

It is CPTP (positive effects and density preparations). We verify
complete PPT preservation directly, not relying on ordinary PPT
state preservation alone. Write P_±=(I±F_swap)/2 on the K×K output.
After partial transposition on input/output Bob factors, using
Φ_K^Γ=F_swap/K and trace duality of Γ, Eq(3) becomes

 (Γ_out Λ Γ_in)(X)= Tr(A_+ X) P_+ + Tr(A_- X) P_-,
 A_+=[I+K Q_test^Γ]/[K(K+1)],
 A_-=[I−K Q_test^Γ]/[K(K−1)].

Both A_±≥0 by the test inequalities and both P_±≥0. Thus the
transposed map is completely positive (sum of positive-effect,
positive-prepare terms; each has PSD Choi matrix A_±^T⊗P_±).
The map is trace preserving as transposition preserves trace.
Consequently (3) is permitted under exactly the complete PPT-P model.

On ω^⊗r its output has overlap Tr(Q_test ω^⊗r)=f with Φ_K, so
it attains the converse value for every r,K. No asymptotic approximation
is needed. For K≤C^r, this is deterministic exact Φ_K. Teleportation
using this maximally entangled state and free classical communication
transmits an arbitrary K-dimensional system perfectly; for the
isotropic output with f<1, ordinary teleportation induces a Weyl/Pauli
mixture with entanglement fidelity exactly f (the isotropic state's
Φ_K weight). The maximally entangled reference test for transmission
is exactly the entanglement-generation task above, so its converse also
applies. Taking logs and r→∞ gives the exact rates and strong converse.

## 4. Rains and zero-error state corollaries

The same W≥P_S gives for every σ in PPT′ and all r,
Tr(P_S^⊗r σ)≤Tr(W^⊗r σ)≤κ^r by partial-transpose norm duality.
This proves exact state Rains of ω^⊗r =r ln C by support measurement
of relative entropy, attained by κ^r ω^⊗r; the norm identity
||ω^Γ||_1=C follows from the above cross and ff/Ω block spectrum.
The all-reference channel upper (or source diamond bound) proves
ordinary, max, and geometric Rényi channel Rains all equal r ln C
at every tensor power; see separate `PLATYPUS-EXACT-RAINS-20261203.md`.
The exact state zero-error PPT-P distillable entanglement, and even
all blocklength one-shot fidelity, are attained by (3). The standard
PPT-distillation SDP and most norm machinery are classical prior art;
the claim here is the exact specialization to this channel family
and its explicit saturating physical effect.

## Primary references and priority/status

- Leditzky et al., *The platypus of the quantum channel zoo*, IEEE TIT
  69 (2023), 3825–3849, arXiv:2202.08380v2, Eq120, Thm3/4.
  https://arxiv.org/html/2202.08380v2#S7.SS2
- Berta–Wilde, *Amortization does not enhance the max-Rains information
  of a quantum channel*, New J. Phys. 20 (2018) 053044,
  https://arxiv.org/abs/1709.04907 (standard assistance model/upper).
- Rains, *A semidefinite program for distillable entanglement*, IEEE TIT
  47 (2001), 2921–2933, https://arxiv.org/abs/quant-ph/0008047.
- Leung–Matthews, *On the power of PPT-preserving and non-signalling
  codes*, IEEE TIT 61 (2015) 4486–4499, https://arxiv.org/abs/1406.7142.
- Fang–Fawzi, *Geometric Rényi divergence and its applications in
  quantum channel capacities*, CMP 384 (2021),
  https://doi.org/10.1007/s00220-021-04064-4.

Bounded source search on 2026-12-03 for platypus + PPT-assisted,
PPT-preserving, exact/zero-error capacity did not locate an earlier
exact value/finite-block theorem. The original platypus article gives
the analytic upper, and prior PPT-P works supply general SDPs and
converses/examples for other channels. This does not establish novelty
or claim to resolve ordinary unassisted QIQCOP op_dfb4aa012543d43a.
The assisted problem is distinct. No human review or Lean endpoint yet.
