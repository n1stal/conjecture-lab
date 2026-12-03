# Purity balls of bounded absolute Schmidt number — version 3

For every positive integer k and every positive semidefinite operator X on a
finite complex bipartite system, squared Frobenius distance at most k from
the identity implies Schmidt number at most k. Consequently every normalized
density operator of total dimension D>k and purity at most 1/(D-k) has
Schmidt number at most k after each global unitary conjugation. **Version 3 proves strict improvement:** for each fixed k≥2 there exists one epsilon_k>0, independent of both local dimensions, such that k may be replaced by k+epsilon_k in both statements. No optimal radius is claimed.

[Mathematical paper (PDF)](paper/paper.pdf) · [TeX source](paper/paper.tex) ·
[Proof outline and prior work](PROOF.md)

## Exact endpoint definitions and statements

    def rankK (k:ℕ)(z:A×B→ℂ):Prop :=
      ∃ a:Fin k→A→ℂ, ∃ b:Fin k→B→ℂ, z=∑ i,prodVec (a i) (b i)
    def schmidtK (k:ℕ)(X:Mat A B):Prop :=
      ∃ N:ℕ, ∃ w:Fin N→ℝ, ∃ z:Fin N→A×B→ℂ,
        (∀ i,0≤w i) ∧ (∀ i,rankK k (z i)) ∧ X=∑ i,w i •dyad (z i) (z i)

Here A and B are arbitrary finite index types, Mat A B is Matrix (A×B)
(A×B) ℂ, prodVec a b (i,j)=a i*b j, dyad z z is the outer product zz†,
eFrob X=∑i,∑j,‖X i j‖², and purity X=(X*X).trace.re.

    theorem SchmidtK.PSD_SNk_of_dim
      (X:Mat A B)(hx:X.PosSemidef)(k:ℕ)
      (hk:Fintype.card (A×B)≤k):schmidtK k X

    theorem SchmidtK.schmidtK_frobenius_radius
      (k:ℕ)(hk:1≤k)(X:Mat A B)
      (hx:X.PosSemidef)(hf:eFrob (X-1)≤(k:ℝ)):schmidtK k X

    theorem SchmidtK.absolute_schmidtK_purity_ball
      (k:ℕ)(hk:1≤k)(X:Mat A B)(hx:X.PosSemidef)(ht:X.trace=1)
      (hd:(k:ℝ)<(Fintype.card (A×B):ℝ))
      (hp:purity X≤((Fintype.card (A×B):ℝ)-(k:ℝ))⁻¹):
      ∀ U:unitary (Mat A B),schmidtK k ((U:Mat A B)*X*(U:Mat A B)ᴴ)

    theorem SchmidtCollar.strict_schmidt_radius (k:ℕ)(hk:2≤k):
      ∃e:ℝ,0<e∧∀(m n:ℕ)(X:Mat (Fin m) (Fin n)),X.PosSemidef→
        eFrob (X-1)≤(k:ℝ)+e→schmidtK k X

    theorem SchmidtCollar.strict_absolute_schmidt_purity (k:ℕ)(hk:2≤k):
      ∃e:ℝ,0<e∧∀(m n:ℕ)(X:Mat (Fin m) (Fin n)),X.PosSemidef→X.trace=1→
        ((k:ℝ)+e)<(Fintype.card (Fin m×Fin n):ℝ)→
        purity X≤((Fintype.card (Fin m×Fin n):ℝ)-((k:ℝ)+e))⁻¹→
        ∀U:unitary (Mat (Fin m) (Fin n)),schmidtK k ((U:Mat (Fin m) (Fin n))*X*(U:Mat (Fin m) (Fin n))ᴴ)

The unnormalized endpoint permits all finite A,B, including empty types. Its
large-k proof covers D≤k explicitly; the trace-one endpoint has D>k so the
displayed reciprocal is positive. Schmidt number uses the literal finite
nonnegative sum cone of rank-k physical projectors, not a surrogate.
There is no premise of separability, PPT, rank deficiency or witness shape.

## Proof structure and verification

Version 1 (radius-two theorem) is independently preserved. Version 2 proves
the full arbitrary-k statement. The k=1 branch is classical Gurvits–Barnum.
The imported five SN2 modules establish k=2. Eleven new modules establish:
- SNkScalarTransform: optimized un-clipped spectral perturbation.
- SNkPolyRoot, SNkGammaAlgebra, SNkGammaRoot: real-root deletion, strictness,
  generating polynomial recurrence and effective-rank estimate.
- SNkClipping, SNkSpectral: closest PSD spectral hyperplane, both cases.
- SNkRank: literal product-tensor rank and compact unit-ray set.
- SNkFrame: physical product-frame determinant transfer to eigenvalues.
- SNkCone: exact closed finite-sum cone and strict separation.
- SNkPhysical: PSD pairing for all k-block-positive witnesses.
- SNkComplete: large-k branch, universal radius and absolute purity theorem.

Version 3 adds the uniform finite-moment bound, product/cofactor frames, quantitative common-factor geometry, an all-codimension-k PSD-relative projection collar, and spectral concentration at the clipped zero-score hyperplane. The extended 158-module source closure (including shared exact Statement interface) is included in dependency order. Five principal endpoints are selected in the comparator. No project oleans are distributed. See the replay receipt and source manifest for verification.

## Reproducibility and scope

Lean toolchain leanprover/lean4:v4.36.0, Mathlib commit
fc4f59e577feb1a4956671bc04ac18aaaf8cd842. With the pinned dependencies,
run bash replay.sh, or set HLAB_LEAN_BIN and HLAB_MATHLIB_LEAN_PATH to
existing tools. HLAB_MATHLIB_LEAN_PATH should contain only dependency
paths, not older project objects. The script builds all project modules
fresh and checks source hashes and endpoint axioms.

This is a PSD-relative radius LOWER BOUND, not largest-radius equality.
It addresses a lower-bound aspect of the question in Mallick–Mukherjee–
Ganguly–Majumdar, arXiv:2604.02439 §VI. No solution to absolute PPT vs
absolute separability or to Clarisse's distinct white-noise ray conjecture
is asserted. The comparison to specific recent sufficient spectral tests
is in the paper, including credit to Abellanet-Vidal et al. and An–Lee.
A bounded primary-source search found no equivalent earlier general all-k
criterion, not an exhaustive priority assertion.

Jaime Nistal (AI-assisted research and formalization, Codex).
The k=1 theorem is prior work of L. Gurvits and H. Barnum (2002).
Included Omega Institute sources are Apache-2.0 licensed at revision
421806efbc64ae57be75f35f051c07e8327d8b36; credit and license retained in
THIRD_PARTY.md and thirdPartyLicense.txt. No author endorsement,
registry acceptance, or human peer review is asserted.

## Palomar challenge/solution layout
Challenge.lean contains only the exact definitions and five challenge
statements with the expected challenge proof placeholders. Solution.lean
imports the actual verified implementation, never Challenge.lean. The
comparator targets the five endpoint theorems and permits only the usual
standard three axioms. This is prepared for preflight, not a public registry
entry. This structural-comparator port preserves every mathematical proof and the
paper, but moves seven endpoint definitions into Statement.lean. Its
definition block is byte-identical to the beginning of Challenge.lean.
The challenge may only import the pinned Mathlib dependencies; the
solution imports Statement rather than Challenge. The fresh source-only
rebuild and precise comparator receipt are in verification. Set
CHECK_COMPARATOR=1 when the platform supports the built-in comparator's
isolated-kernel runner. No isolation is disabled by this package.
