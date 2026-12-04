module
public import SimplexObstruction
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
@[expose] public section
noncomputable section
set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false

open scoped BigOperators
open FiniteQuantumNoUnit
namespace SimplexQuantum
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- The actual binary Popescu--Rohrlich correlation, with its uniform
half-valued marginals. -/
def PR : NSBehavior Bool Bool Bool Bool where
  prob x y a b := if (a != b) = (x && y) then (1/2:ℝ) else 0
  left _ _ := 1/2
  right _ _ := 1/2
  nonneg := by
    intro x y a b
    cases x <;> cases y <;> cases a <;> cases b <;> norm_num
  left_mass := by intro x y a; cases x <;> cases y <;> cases a <;>
    simp [Fintype.sum_bool] <;> norm_num
  right_mass := by intro x y b; cases x <;> cases y <;> cases b <;>
    simp [Fintype.sum_bool] <;> norm_num
  left_norm := by intro x; simp [Fintype.sum_bool] <;> norm_num
  right_norm := by intro y; simp [Fintype.sum_bool] <;> norm_num

def prFamily (_:Unit) : NSBehavior Bool Bool Bool Bool := PR

/-- The dyadic rationals embedded in the reals. -/
def Dyadic : Subalgebra ℤ ℝ where
  carrier := {x | ∃ k:ℕ,∃ z:ℤ,x=(z:ℝ)/(2:ℝ)^k}
  zero_mem' := by exact ⟨0,0,by norm_num⟩
  one_mem' := by exact ⟨0,1,by norm_num⟩
  add_mem' := by
    rintro a b ⟨k,z,rfl⟩ ⟨l,w,rfl⟩
    refine ⟨k+l,z*2^l+w*2^k,?_⟩
    push_cast
    rw [pow_add]
    field_simp <;> ring
  mul_mem' := by
    rintro a b ⟨k,z,rfl⟩ ⟨l,w,rfl⟩
    refine ⟨k+l,z*w,?_⟩
    push_cast
    rw [pow_add]
    ring
  algebraMap_mem' := by
    intro z
    exact ⟨0,z,by simp [algebraMap_int_eq]⟩

theorem one_half_dyadic : (1/2:ℝ)∈Dyadic := by
  exact ⟨1,1,by norm_num⟩

theorem pr_marg_ring_subset : marginalRing prFamily ≤ Dyadic := by
  unfold marginalRing
  apply Algebra.adjoin_le
  rintro _ ⟨⟨r,x,a⟩,rfl⟩
  exact one_half_dyadic

local instance primeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem one_third_not_dyadic : (1/3:ℝ)∉Dyadic := by
  rintro ⟨k,z,h⟩
  have h2 : (2:ℝ)^k = 3*(z:ℝ) := by
    field_simp at h
    linarith
  have hZ : (2:ℤ)^k=3*z := by exact_mod_cast h2
  have hmod := congrArg (fun n:ℤ => (n:ZMod 3)) hZ
  push_cast at hmod
  have h3 : (3:ZMod 3)=0 := by decide
  rw [h3,zero_mul] at hmod
  exact (pow_ne_zero _ (by decide : (2:ZMod 3)≠0)) hmod


/-- Fixed, explicit dimension-six, sixteen-setting quantum experiment:
even arbitrarily many but finitely selected binary PR boxes cannot
meet its perfect orthogonality-support constraints. -/
theorem fixed_6_PR_obstruction : FixedObstruction prFamily 3 := by
  apply obstruction_from_missing prFamily (by decide : 0<(3:ℕ))
  intro h
  exact one_third_not_dyadic (pr_marg_ring_subset h)

theorem fixed_6_settings : Fintype.card (Context 3)=16 := by decide
theorem fixed_6_dimension : Fintype.card (Coord 3)=6 := by decide

#print axioms fixed_6_PR_obstruction
end SimplexQuantum
