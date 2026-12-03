module
public import SparseWitness
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate BigOperators
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PPTBoundary
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def total (I J : Type*) [Fintype I] [Fintype J] (t : ℝ) :=
  (Fintype.card (I×J):ℝ)-1-2*t+4*t^2

def density (a : Fin 3 ↪ I) (b : Fin 3 ↪ J) (t : ℝ) := (total I J t)⁻¹ • raw a b t

theorem card_nine (a : Fin 3 ↪ I) (b : Fin 3 ↪ J) : 9 ≤ Fintype.card (I×J) := by
  have h1 := Fintype.card_le_of_embedding a
  have h2 := Fintype.card_le_of_embedding b
  simp only [Fintype.card_fin] at h1 h2
  simpa using Nat.mul_le_mul h1 h2

theorem total_pos (a : Fin 3 ↪ I) (b : Fin 3 ↪ J) (t : ℝ) : 0 < total I J t := by
  have hc : (9:ℝ) ≤ (Fintype.card (I×J):ℝ) := by exact_mod_cast card_nine a b
  unfold total; nlinarith [sq_nonneg (2*t-1/2)]

theorem diag_as_spikes (a : Fin 3 ↪ I) (b : Fin 3 ↪ J) (t : ℝ) (i : I×J) :
    diagR a b t i =
    1 + (if i=key a b 0 0 then 4*t^2-1 else 0)
      - (if i=key a b 1 2 then t else 0) - (if i=key a b 2 1 then t else 0) := by
  unfold diagR
  by_cases h0 : i = key a b 0 0 <;> by_cases h1 : i = key a b 1 2 <;>
    by_cases h2 : i = key a b 2 1 <;> simp [h0,h1,h2]

theorem sum_diag (a : Fin 3 ↪ I) (b : Fin 3 ↪ J) (t : ℝ) :
    ∑ i, diagR a b t i = total I J t := by
  simp_rw [diag_as_spikes]
  simp [sum_add_distrib,sum_sub_distrib,total]
  ring

theorem sym_trace_zero {K : Type*} [Fintype K] [DecidableEq K] {p q : K} (hpq : p ≠ q)
    (z : ℝ) : (sym p q z).trace = 0 := by
  simp [sym,hpq,hpq.symm]

theorem trace_raw (a : Fin 3 ↪ I) (b : Fin 3 ↪ J) (t : ℝ) :
    (raw a b t).trace = (total I J t : ℂ) := by
  have h1 : key a b 0 0 ≠ key a b 1 1 := by simp [key]
  have h2 : key a b 0 2 ≠ key a b 2 0 := by simp [key]
  rw [raw,trace_add,trace_add,sym_trace_zero h1,sym_trace_zero h2,add_zero,add_zero,trace_diagonal]
  exact_mod_cast sum_diag a b t

theorem density_trace (a : Fin 3 ↪ I) (b : Fin 3 ↪ J) (t : ℝ) :
    (density a b t).trace = 1 := by
  rw [density,trace_smul,trace_raw]
  simp [Algebra.smul_def,(total_pos a b t).ne']

theorem density_PPT_entangled (a : Fin 3 ↪ I) (b : Fin 3 ↪ J) {t : ℝ}
    (ht : 0 < t) (hu : 2*t ≤ 1) :
    (density a b t).trace = 1 ∧ (density a b t).PosSemidef ∧
    (HildebrandPhysical.pt (density a b t)).PosSemidef ∧ ¬ Separable (density a b t) := by
  have hu' := inv_pos.mpr (total_pos a b t)
  refine ⟨density_trace a b t,(raw_psd a b ht.le hu).smul hu'.le,?_,?_⟩
  · change (((total I J t)⁻¹ : ℝ) • HildebrandPhysical.pt (raw a b t)).PosSemidef
    exact (raw_pt_psd a b ht.le hu).smul hu'.le
  · intro h
    have hz := test_nonneg_of_separable a b ht.le h
    rw [density,test_smul,test_raw] at hz
    exact (not_lt_of_ge hz) (mul_neg_of_pos_of_neg hu' (by nlinarith [pow_pos ht 3]))

#print axioms density_PPT_entangled
end
end PPTBoundary
