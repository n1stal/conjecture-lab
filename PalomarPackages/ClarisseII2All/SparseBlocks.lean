module
public import Physical
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open Matrix
open scoped ComplexOrder ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
namespace PPTBoundary
noncomputable section
variable {K : Type*} [DecidableEq K]

/-- Symmetric off-diagonal pair with real coefficient. -/
def sym (u v : K) (c : ℝ) : Matrix K K ℂ := single u v (c:ℂ) + single v u (c:ℂ)

def cell (i : K) (c : ℝ) : Matrix K K ℂ := single i i (c:ℂ)

theorem rankPair_psd {u v : K} (h : u ≠ v) (a b : ℝ) :
    (cell u (a^2) + cell v (b^2) + sym u v (a*b)).PosSemidef := by
  let f := fun i : K => if i = u then (a:ℂ) else if i = v then (b:ℂ) else 0
  convert posSemidef_vecMulVec_self_star f using 1
  ext i j
  by_cases iu : i=u <;> by_cases iv : i=v <;> by_cases ju : j=u <;> by_cases jv : j=v <;>
    simp_all [cell,sym,f,vecMulVec,Matrix.single_apply,Pi.star_apply,eq_comm,pow_two]; ring

/-- The low pair has diagonal 1 and real off-diagonal −2t for t≤1/2. -/
theorem secondPair_psd {u v : K} (h : u ≠ v) {t : ℝ} (ht : 0 ≤ t) (hu : 2*t ≤ 1) :
    (cell u 1 + cell v 1 + sym u v (-2*t)).PosSemidef := by
  let c := Real.sqrt (2*t)
  have hc : c^2 = 2*t := Real.sq_sqrt (by positivity)
  have h' := rankPair_psd h c (-c)
  have hdiag : (diagonal (fun i : K => if i=u ∨ i=v then ((1-2*t:ℝ):ℂ) else 0)).PosSemidef := by
    apply PosSemidef.diagonal
    intro i; change (0:ℂ) ≤ if i=u ∨ i=v then ((1-2*t:ℝ):ℂ) else 0
    split_ifs
    · exact_mod_cast sub_nonneg.mpr hu
    · exact le_rfl
  convert h'.add hdiag using 1
  ext i j
  by_cases iu : i=u <;> by_cases iv : i=v <;> by_cases ju : j=u <;> by_cases jv : j=v <;>
    by_cases ij : i=j <;>
    simp_all [cell,sym,Matrix.single_apply,Matrix.diagonal_apply,eq_comm,hc,
      show c * -c= -(2*t) by nlinarith]

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
open HildebrandPhysical
theorem pt_single' (p q : I × J) (c : ℂ) :
    pt (single p q c) = single (q.1,p.2) (p.1,q.2) c := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [pt,Matrix.single_apply,Prod.ext_iff,and_left_comm,and_comm,and_assoc]

theorem pt_sym (p q : I × J) (c : ℝ) :
    pt (sym p q c) = sym (q.1,p.2) (p.1,q.2) c := by
  unfold sym
  change pt (single p q (c : ℂ)) + pt (single q p (c:ℂ)) = _
  rw [pt_single',pt_single']

theorem pt_diagonal' (d : I × J → ℂ) : pt (diagonal d) = diagonal d := by
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases hi : i=k <;> by_cases hj : j=l <;> simp_all [pt,Matrix.diagonal_apply,eq_comm]

end
end PPTBoundary
