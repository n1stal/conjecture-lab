# An entanglement-breaking Pauli channel with nonstabilizer output
December 3, 2026. Jaime Nistal, with substantial AI assistance (Codex).

**Theorem.** There exists an entanglement-breaking Pauli channel on seven physical qubits and a pure normalized input whose output is outside the convex hull STAB_7 of all pure stabilizer projectors. This refutes Kitzinger–Eisert–Kunjwal, *Bound magic in multi-qubit systems*, arXiv:2611.34872v1, Conjecture 4. This is an existential counterexample to the entire universally quantified conjecture. We make no minimum-qubit or priority claim.

## Exact data and physical channel
Let G=F₂⁷; d=128. Computational basis indexed by little-endian binary integers 0..127. Raw Pauli P_{x,z}=X_x Z_z, where X_x|j>=|j+x>, Z_z|j>=χ(z,j)|j>, χ(z,j)=(-1)^{z·j}. These are tensor Pauli matrices up to global phase. Take the real integer vector u (row-major)
```
-10 -5 -9 -8 -9 -10 -10 9 -7 10 9 -8 8 10 -8 -10
8 7 -10 8 -11 -7 6 8 -11 6 9 -8 -11 -10 -9 -10
6 8 -10 10 -10 -7 -9 -9 9 -8 -8 -6 6 11 8 10
10 -10 -11 -12 10 11 -7 -10 -10 11 -8 9 10 8 -7 9
8 9 -6 8 -11 -9 10 -7 9 -9 10 3 8 -9 -9 8
10 -9 -6 8 9 9 -12 -8 11 -11 10 -10 -10 9 6 7
9 8 8 9 9 -8 -10 7 10 -10 8 12 3 -9 8 5
-9 2 -9 10 -9 11 -10 -9 -9 -7 -8 6 -6 10 -7 -10
```
Put S=∑u_j²=10028, ψ=u/√S, Q_{x,z}=P_{x,z}|ψ><ψ|P_{x,z}†. Define N(ρ)=d⁻¹∑_{x,z}Tr(Q_{x,z}ρ)Q_{x,z} on all complex matrices. Entry Q_{x,z}[i,j]=χ(z,i+j)ψ_{i+x}ψ_{j+x}. Character orthogonality ∑_zχ(z,y)=d·1_{y=0} gives ∑Q=dI, so Q/d is a normalized POVM and the map is measure-and-prepare (hence entanglement breaking). Its literal normalized Choi matrix is d⁻²∑Q^T⊗Q, an explicit convex mixture of normalized product projectors, also certifying separability.

Expansion and character orthogonality show
```
N(ρ)[i,j]=∑_{x,a}ψ_{i+x}ψ_{j+x}ψ_{i+a+x}ψ_{j+a+x}ρ[i+a,j+a].
```
For δ=i+j, g_a(v)=ψ_v ψ_{v+a}, the coefficient of ρ[i+a,j+a] is ∑_v g_a(v)g_a(v+δ). The Walsh autocorrelation identity gives
```
∑_v g_a(v)g_a(v+δ)=d⁻¹∑_b χ(b,δ)(∑_v χ(b,v)g_a(v))².
```
Indeed expand the square and use character orthogonality to restrict the two summed vectors to v'=v+δ. Thus N(ρ)=∑p_{a,b}P_{a,b}ρP_{a,b}† on **every** matrix, with p_{a,b}=d⁻¹(∑_vχ(b,v)ψ_v ψ_{v+a})²≥0. Parseval gives ∑p=∑_{a,v}ψ_v²ψ_{v+a}²=1. This proves quantum channel and Pauli properties, not a PPT surrogate.

## A witness on all stabilizer states
For odd n,d=2^n, let e=|0^n>, f=|+^n>, t=d⁻¹/², c=3/(2√2), W=|e><e|+|f><f|−c(|e><f|+|f><e|). For every normalized pure stabilizer s, write α=<e|s>, β=<f|s>, a=|α|²,b=|β|²,g=α conjugate(β). The pure projector is the average of the signed commuting Pauli stabilizer group of size d; entries are Gaussian integers divided by d. To prove this standard formula, group average is Hermitian idempotent of trace1, fixes s, so it is exactly the rank-one projector onto s. Overlap a is zero or 2^r/d: only the pure Z subgroup contributes on e. If any unsigned Z in that subgroup has negative sign, e is orthogonal to s by its stabilizer eigenvalue. Otherwise every contributing term is +1 and subgroup size is a power of two. Identically b via pure X.

If either a or b is zero, W expectation a+b−2c Re g≥0. When positive and unequal, their ratio is a nontrivial power of two, so a+b≥(3/√2)√(ab)=2c√(ab)≥2c Re g. When a=b>0, the Gaussian-integral projector entries imply g=(t/d)(M+iN) for integers M,N. Then M²+N²=d·2^(2r)=2^(n+2r), an odd power of 2. Modulo four, if exponent≥2 both M,N even; divide by4 and descend to exponent1, where M²=N²=1. Hence Re g≤|g|/√2=a/√2, and 2c Re g≤3a/2<2a. All stabilizer projectors and therefore their entire convex hull have nonnegative W expectation.

## Exact negative expectation of actual output
Take n=7; t=√2/16 and c=3√2/4. Input φ=(e+f)/√(2(1+t)); normalized since <e,f>=t. Denote ρ=|φ><φ|. Let h_z=∑_jχ(z,j)u_j, A=χ(z,x)u_x, B=h_z, E=d A²+B²,F=AB. The e and f amplitudes of P_{x,z}ψ are A/√S and tB/√S. Thus
```
d⁻¹Tr(Q_{x,z}ρ)=(E+16√2 F)/(2d²(1+t)S),
Tr(W Q_{x,z})=(E−24F)/(d S).
```
Summing the branches gives Tr(W N(ρ))=(R+√2 T)/(2d³(1+t)S²), with R=∑E(E−24F), T=16∑F(E−24F). Write U4=∑u⁴, H4=∑h⁴. Parseval ∑h²=dS and Walsh inversion ∑_zχ(x,z)h_z=du_x give
```
∑E²=d³U4+2d²S²+dH4, ∑EF=d²U4+H4, ∑F²=dS²,
R=(d−24)(d²U4+H4)+2d²S²,
T=16(d²U4+H4−24dS²).
```
Exact integer evaluation: S=10028,U4=887384,H4=14593487872; R=6324944052224, T=−4476645457920; 2T²−R²=75791848067779342106624>0. R>0>T, so R+√2T<0. The denominator is positive. Therefore N(ρ) is a genuine nonstabilizer density matrix, and the conjectured convex hull equality fails. The accompanying exact_counterexample.py independently computes both direct sums and these closed forms, with only integer/rational arithmetic. The result uses no numerical membership test.

## Context and provenance
The stabilizer pair witness constant comes from Kitzinger–Eisert–Kunjwal Eq.30; the Gaussian-integer odd-distance generalization also appears in Lluis Eriksson's Nov26 AIRR v1 https://airr.science/papers/ARR-2026-5653A5SAM19S2T7V/versions/v1/ (their Conjecture4 result is explicitly n=2). Eriksson's Nov27 AIRR v1 https://airr.science/papers/ARR-2026-6EX7ATR41199ZSPB/versions/v1/ resolves the depolarizing family and gives PPT even-n constructions. Neither is a general EB counterexample. Patra, Gupta, Ferraro and Sen De, arXiv:2409.04425, study single-qubit and tensor-product magic-breaking. Our new ingredient is the near-flat real seed. The source theorem places outputs of PPT Pauli channels in a stabilizer-closed set from which pure magic is not distillable. EB implies PPT, so this is also bound magic under their theorem, without Choi bound entanglement. This is an application of their theorem, not an independent nondistillability proof. See https://arxiv.org/html/2611.34872v1.

## Verification status
The exact counterexample was independently audited mathematically twice, including independent computation of the displayed seed, actual channel, stabilizer witness and integer numerator. The original 20-module physical Lean development has passed a complete fresh source-only strict replay (Lean 4.36.0, pinned Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842). `EBMagic.eb_pauli_counterexample` and `EBMagic.explicit_eb_pauli_counterexample` have only `[propext, Classical.choice, Quot.sound]`. No admitted theorem or external numerical oracle. The `decide +kernel` integer Walsh certificate and the literal physical PSD/trace-one, separable Choi, Pauli and STAB convex-hull properties are included. See `SOURCE-SCOPE.md` for semantic alignment and `PORT-VERIFICATION.md` for the exact module-system port verification. The manuscript PDF is provided with LaTeX source. This verifies the full universal-conjecture disproof, not a numerical proxy or partial parameter case. Human peer review and external registration have not been claimed.
