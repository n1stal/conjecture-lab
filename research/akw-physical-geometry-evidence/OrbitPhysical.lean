module
public import Rearrange
@[expose] public section
open Finset Matrix
open scoped BigOperators ComplexConjugate ComplexOrder
namespace HildebrandPhysical
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def orient (U : unitary (Matrix ι ι ℂ)) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (U : Matrix ι ι ℂ) * A * star (U : Matrix ι ι ℂ)

theorem orient_comp (U V : unitary (Matrix ι ι ℂ)) (A : Matrix ι ι ℂ) :
    orient (U*V) A = orient U (orient V A) := by
  simp [orient,Matrix.mul_assoc]

theorem orient_prod (U : unitary (Matrix ι ι ℂ)) (A B : Matrix ι ι ℂ) :
    orient U A * orient U B = orient U (A*B) := by
  simp [orient,Matrix.mul_assoc,← Matrix.mul_assoc (star (U : Matrix ι ι ℂ)) (U : Matrix ι ι ℂ),
    U.property.1]

theorem trace_orient (U : unitary (Matrix ι ι ℂ)) (A : Matrix ι ι ℂ) :
    (orient U A).trace = A.trace := by
  rw [orient,Matrix.trace_mul_cycle,U.property.1,Matrix.one_mul]

theorem orbit_trace_iff {W : Matrix ι ι ℂ} (hW : W.IsHermitian) (x : ι → ℝ) :
    (∀ U : unitary (Matrix ι ι ℂ), 0 ≤ ((orient U (diagR x) * W).trace).re) ↔
    ∀ σ : Equiv.Perm ι, 0 ≤ ∑ i, x (σ i)*(hW.eigenvalues i) := by
  rw [← all_diag_traces_iff x hW.eigenvalues]
  let V := hW.eigenvectorUnitary
  have hw : W = orient V (diagR hW.eigenvalues) := by
    simpa [V,orient,diagR,Unitary.conjStarAlgAut_apply,Function.comp_def] using hW.spectral_theorem
  constructor
  · intro h U
    have h' := h (V*U)
    rw [orient_comp,hw,orient_prod,trace_orient] at h'
    exact h'
  · intro h U
    have h' := h (V⁻¹*U)
    change 0 ≤ ((orient (V⁻¹*U) (diagR x) * diagR hW.eigenvalues).trace).re at h'
    rw [← trace_orient V (orient (V⁻¹*U) (diagR x) * diagR hW.eigenvalues),
      ← orient_prod,← orient_comp,← mul_assoc,mul_inv_cancel,one_mul,← hw] at h'
    exact h'

theorem trace_PTpure (A : Matrix (ι×κ) (ι×κ) ℂ) (B : Matrix κ ι ℂ) :
    (A * pt (pure B)).trace =
    star (fun p : ι×κ => B p.2 p.1) ⬝ᵥ (pt A *ᵥ fun p : ι×κ => B p.2 p.1) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,pt,pure,Matrix.mulVec,dotProduct,
    Fintype.sum_prod_type,Pi.star_apply,Finset.mul_sum]
  let f := fun (i j : ι) (a b : κ) => A (i,a) (j,b) * (B b i * conj (B a j))
  change (∑ i, ∑ a, ∑ j, ∑ b, f i j a b) = _
  calc
    _ = ∑ i, ∑ j, ∑ a, ∑ b, f i j a b := by
      apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
    _ = ∑ j, ∑ i, ∑ a, ∑ b, f i j a b := Finset.sum_comm
    _ = ∑ j, ∑ a, ∑ i, ∑ b, f i j a b := by
      apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
    _ = _ := by
      simp only [f]
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro b _
      change _ = conj (B a j) * (A (i,a) (j,b) * B b i)
      ring

theorem herm_pt {A : Matrix (ι×κ) (ι×κ) ℂ} (hA : A.IsHermitian) : (pt A).IsHermitian := by
  apply Matrix.IsHermitian.ext; intro p q
  exact hA.apply _ _

theorem trace_product_real {A W : Matrix ι ι ℂ} (ha : A.IsHermitian) (hw : W.IsHermitian) :
    (A*W).trace.im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  change star (A*W).trace = _
  rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,ha.eq,hw.eq,Matrix.trace_mul_comm]

theorem diagR_herm (x : ι → ℝ) : (diagR x).IsHermitian := by
  apply Matrix.isHermitian_diagonal_of_self_adjoint
  ext i; simp

theorem orient_herm (U : unitary (Matrix ι ι ℂ)) {A : Matrix ι ι ℂ}
    (ha : A.IsHermitian) : (orient U A).IsHermitian :=
  Matrix.isHermitian_mul_mul_conjTranspose _ ha

/-- Physical definition: the partial transpose remains positive for every global unitary
orientation of the diagonal density with the prescribed real spectrum. External
trace-one and nonnegativity conditions can be imposed separately. -/
def physicalAPPT (x : (ι×κ) → ℝ) : Prop :=
  ∀ U : unitary (Matrix (ι×κ) (ι×κ) ℂ), (pt (orient U (diagR x))).PosSemidef

theorem physical_iff_all_pure_orbits (x : (ι×κ) → ℝ) :
    physicalAPPT x ↔ ∀ (B : Matrix κ ι ℂ) (σ : Equiv.Perm (ι×κ)),
       0 ≤ ∑ i, x (σ i) * (pure_pt_hermitian B).eigenvalues i := by
  constructor
  · intro h B
    apply (orbit_trace_iff (pure_pt_hermitian B) x).mp
    intro U
    rw [trace_PTpure]
    exact (Complex.nonneg_iff.mp ((h U).dotProduct_mulVec_nonneg _)).1
  · intro h U
    let A := orient U (diagR x)
    have ha : A.IsHermitian := orient_herm U (diagR_herm x)
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (herm_pt ha)
    intro z
    let B : Matrix κ ι ℂ := fun a i => z (i,a)
    have hf := (orbit_trace_iff (pure_pt_hermitian B) x).mpr (h B) U
    have hr := trace_product_real ha (pure_pt_hermitian B)
    have he := (Complex.nonneg_iff.mpr ⟨hf,hr.symm⟩ :
        0 ≤ (A * pt (pure B)).trace)
    rw [trace_PTpure A B] at he
    exact he

end
end HildebrandPhysical

