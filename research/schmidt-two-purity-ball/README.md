# Schmidt-number-two purity ball: formal verification artifact

This package establishes that every positive semidefinite complex matrix on any
finite bipartite system with squared Frobenius distance at most 2 from the identity
has Schmidt number at most two. A trace-one density operator of total dimension
D>2 with purity at most 1/(D-2) has Schmidt number at most two after every global
unitary conjugation.

## Exact statements

    def rankTwo (z:A×B→ℂ):Prop :=
      ∃ a c:A→ℂ, ∃ b d:B→ℂ, z=prodVec a b+prodVec c d

    def schmidtTwo (X:Mat A B):Prop :=
      ∃ N:ℕ, ∃ w:Fin N→ℝ, ∃ z:Fin N→A×B→ℂ,
        (∀ i,0≤w i) ∧ (∀ i,rankTwo (z i)) ∧
          X=∑ i,w i •dyad (z i) (z i)

Here prodVec a b (i,j)=a i*b j, dyad z z is the pure projector (allowing
unnormalized z), Mat A B is Matrix (A×B) (A×B) ℂ, eFrob X is ∑ i,∑ j,‖X i j‖²,
and purity X is (X*X).trace.re. A and B are arbitrary finite index types.

    theorem SchmidtTwo.schmidtTwo_frobenius_radius_two
        (X:Mat A B)(hx:X.PosSemidef)(hf:eFrob (X-1)≤2):
        schmidtTwo X

    theorem SchmidtTwo.absolute_schmidtTwo_purity_ball
        (X:Mat A B)(hx:X.PosSemidef)(ht:X.trace=1)
        (hd:2<(Fintype.card (A×B):ℝ))
        (hp:purity X≤((Fintype.card (A×B):ℝ)-2)⁻¹):
        ∀ U:unitary (Mat A B),
          schmidtTwo ((U:Mat A B)*X*(U:Mat A B)ᴴ)

The unnormalized endpoint includes empty local index types. There is no
additional premise of separability, rank deficiency, witness decomposition,
or spectral positioning.

## Proof structure and verification
SN2SpectralReal: scalar concentration and radius-two spectral inequality.
SN2Frame: positivity on actual pairs of product vectors and finite product-frame
inequality. SN2Rank: compactness of genuine rank-two unit generators by finite
Gram–Schmidt. SN2SpectralBridge: exact physical spectral theorem, radius-one
separable perturbations and nonnegative pairing with every two-block-positive
Hermitian witness. SN2Complete: closed finite-sum cone, strict finite-dimensional
separation, physical radius theorem and global-unitary purity corollary.

The five new modules passed Lean 4.36.0 with warning-as-error. The principal
theorems print exactly propext, Classical.choice, Quot.sound as their axioms.
They use the classical Gurvits–Barnum radius-one separable-ball theorem,
formalized in the attributed Omega Institute development. The prior 57-module
PPT-ball bundle and later strict qubit library supply reusable lemmas.
This includes the entire 81-module project-source dependency closure in
topological build order. Four inherited Omega modules use the API-compatible
strictly checked spelling from the prior 57-module artifact instead of the
earlier local deprecated spellings; the changes concern linter options,
renamed imports and equivalent tactics. See THIRD_PARTY.md and MANIFEST.tsv.

## Reproducibility
Lean toolchain leanprover/lean4:v4.36.0.
Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
With exact dependencies installed, run bash replay.sh, or set HLAB_LEAN_BIN
and HLAB_MATHLIB_LEAN_PATH to existing pinned tools. The replayer checks source
hashes, compiles all project modules into a fresh temporary directory, and
checks endpoint axioms. No project oleans are included.

## Scope and credit
This establishes a PSD-relative radius lower bound, not sharpness or maximality.
It is distinct from the unrestricted Hermitian separability ball, absolute-PPT
versus absolute separability, and Clarisse's random-robustness conjecture.
No human peer review or registry acceptance is asserted. A bounded primary-source
search did not find an equivalent earlier general radius-two result; this is not
an exhaustive priority claim.

Jaime Nistal, AI-assisted research and formalization (Codex).
The radius-one theorem is prior work of L. Gurvits and H. Barnum, 2002.
The included Omega sources are Apache-2.0 licensed at the pinned revision in
THIRD_PARTY.md; the original license is included.
