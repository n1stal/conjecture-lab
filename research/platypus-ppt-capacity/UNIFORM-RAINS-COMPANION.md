# Exact Rains information, including all tensor powers, of symmetric platypus channels

3 December 2026 UTC. Mathematical proof, no Lean or priority claim. This is a
capacity-bound obstruction, not resolution of the unassisted quantum capacity
or unrestricted spin alignment. Keep grouped with the open spin notebook.

## Original channel and known upper bound

Leditzky, Leung, Siddhu, Smith, Smolin, arXiv:2202.08380v2 §3.2/§7.2
(the symmetric qutrit is the m=2 member), define M_{m+1}, m≥1, by isometry

 V|f> = m^{-1/2} Σ_{i=1}^m |i>_B|i>_E,
 V|i> = |f>_B|i>_E,

with input/output dimensions m+1 and environment m. Theorem 3 gives the transposition equality for m=2; Theorem 4
constructs the diamond upper bound ||T_B∘M||_diamond ≤ 1+1/√m for
all m (the explicit input below also attains it).
The usual unassisted capacity question for m=2 asks whether the smaller
log phi is attainable as an exact upper bound (QIQCOP op_dfb4aa012543d43a).
The geometric-Rényi Rains bound of Fang–Fawzi (CMP 384 (2021),
DOI 10.1007/s00220-021-04064-4, arXiv:1909.05758), Def10/11 and Thm12,
can improve max-Rains in general, and the asymmetric platypus family in
Fig1 of the original paper illustrates numeric improvement away from the
symmetric point. The following shows a precise obstruction at every
symmetric dimension, even for the Umegaki Rains information and all tensor
powers.

## State support witness

On R⊗B with each local basis {f,1,...,m}, take orthonormal
 v_i=(|f,i>+|i,f>)/√2,
 u_i=(|f,i>−|i,f>)/√2.
Set P=Σ_i P_{v_i}, Pcross=Σ_i(P_{|f,i>}+P_{|i,f>}), and
 K=Σ_i (|f,i><i,f|+|i,f><f,i|).
Let Ω=m^{-1/2}Σ_i|i,i> (unit), and
 Z=Pcross+|f,f><Ω|+|Ω><f,f|.
The summands are on the orthogonal subspaces cross and span{ff,Ω}.
Consequently Z is Hermitian, ||Z||∞=1. Partial transpose on B gives
 Z^Γ=Pcross+K/√m.
It has eigenvalue 1+1/√m on span{v_i}, 1−1/√m on span{u_i}, and zero
elsewhere. Define κ=1/(1+1/√m), W=κ Z^Γ. Then W≥P≥0 and
||W^Γ||∞=κ. (m=1 allowed: the antisymmetric eigenvalue is zero.)

For r≥1, W^{⊗r}≥P^{⊗r}≥0 by tensor-product order. For every σ≥0
with ||σ^Γ||_1≤1 on the bipartition R^r:B^r,

 Tr(P^{⊗r}σ) ≤ Tr(W^{⊗r}σ)
   = Tr((W^Γ)^{⊗r} σ^Γ) ≤ κ^r.

This is an exact dual witness giving multiplicative support bound, not
an inference from a one-copy relative-entropy inequality.

## Explicit channel input and sharp state Rains value

Use pure channel input-reference state
 |χ> = |f,f>/√2 + (2m)^(-1/2)Σ_i|i,i>.
The actual output on R⊗B after channel and tracing environment is
 ω=(id⊗M)(P_χ)=P/m.
Indeed the environment-i vector is (|f,i>+|i,f>)/√(2m), orthogonal
across i. Its PT is Pcross/(2m) + (|ff><Ω|+h.c.)/(2√m), hence
||ω^Γ||_1 = 1+1/√m = κ^(-1).

The Rains set PPT′ consists of σ≥0, ||σ^Γ||_1≤1 (subnormalized).
The two-outcome support measurement {P^{⊗r}, I−P^{⊗r}} sends
ω^{⊗r} to the point mass (1,0), and sends σ to a nonnegative vector
with first entry ≤κ^r. By data processing of Umegaki relative entropy,

 D(ω^{⊗r}||σ) ≥ −ln Tr(P^{⊗r}σ) ≥ r ln(1+1/√m).

The convention for subnormalized comparator here is the ordinary
Tr ρ(logρ−logσ), as in Fang–Fawzi Eq57, not one adding trace deficit.
The bound is attained: σ=κ^r ω^{⊗r} has PT trace norm one by tensor
multiplicativity, and gives the displayed divergence exactly. Therefore
Rains R(ω^{⊗r})=r ln(1+1/√m). The same argument applies to each standard
Petz/sandwiched/geometric Rényi divergence in its data-processing range,
whose classical point-mass and scalar-comparator formulas are identical.
In particular the geometric Rényi hierarchy α∈(1,2] and its BS limit
cannot improve the symmetric bound, despite its usefulness more broadly.

## Exact channel Rains information at every block length

For arbitrary pure-input-reference state η into M^{⊗r}, write
 ζ=(id⊗M^{⊗r})(η). Its PT norm
 t=||ζ^Γ||_1 ≤ ||T_B∘M^{⊗r}||_diamond
 ≤ (1+1/√m)^r by diamond tensor multiplicativity and source upper bound.
Also t≥Tr ζ=1. Taking comparator ζ/t ∈ PPT′ gives
 Rains R(ζ)≤ln t≤r ln(1+1/√m), likewise each of the above divergences.
Together with χ^{⊗r}, this proves exactly

 R(M_{m+1}^{⊗r}) = \widehat R_α(M_{m+1}^{⊗r})
 = R_max(M_{m+1}^{⊗r}) = r ln(1+1/√m).

Here channel Rains is the max over input purifications of the state Rains
quantity (Fang–Fawzi Def11). For R_max use same support test or sandwich
between ordinary Rains and the scaling comparator. The block regularized
Rains bound remains identical; no claim that unassisted or PPT-assisted
actual quantum capacity equals this value. All logs can be divided by ln2
for base-2 units. For m=2, lower q1=lnφ≈.48121 vs exact Rains ln(1+1/√2)
≈.53480 (natural units); the capacity gap remains.

## General weighted balanced support state (one-copy exact variational form)

The same subspace P gives a useful extension. Let ω_q=Σ_i q_i P_{v_i}
for arbitrary probability q_i (e.g. choose input flag weight 1/2
and label i weight q_i/2 for nonsymmetric noise q). Then

 R(ω_q) = min_{x_i≥0, Σ_i x_i+||x||_2≤1} Σ_i q_i ln(q_i/x_i).

Proof: for any positive comparator σ define
 d_i=σ_{fi,fi}+σ_{if,if}, c_i=Re σ_{fi,if},
 x_i=<v_i|σ|v_i>=d_i/2+c_i, y_i=d_i−x_i≥0 by positivity.
A trace-norm dual test on the disjoint cross span and the offdiagonal
ff↔span{ii}, with offdiagonal vector chosen as normalized complex
conjugate of its actual PT entries, gives
 ||σ^Γ||_1 ≥ Σ d_i + 2||c||_2
  = Σ x_i+Σ y_i+||x−y||_2 ≥ Σ x_i+||x||_2.
(The last follows triangle and ||y||_2≤Σy.) Measuring the individual
v_i projectors plus complement lower bounds D by the classical objective.
Conversely σ=Σ x_i P_{v_i} attains that objective, and its PT norm is
exactly Σx_i+||x||_2 by the explicit two-block spectrum, so the formula
is exact. For all q_i>0 the strictly convex minimizing x is positive,
constraint saturated, and KKT gives q_i=x_i(1+x_i/||x||_2); the Lagrange
multiplier is one by dotting with x. Uniform q recovers κ/m. This weighted
formula is not here claimed to be the full asymmetric channel optimum.

No external submission. Primary prior sources: Leditzky et al.
https://arxiv.org/html/2202.08380v2#S7.SS2 and Fang–Fawzi
https://doi.org/10.1007/s00220-021-04064-4 (Defs10–11, Thm12, Prop13).
