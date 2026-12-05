module
public import NormingBase
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.Data.Multiset.Count

@[expose] public section
noncomputable section
namespace ErdosDiscreteNorm

open Finset Matrix
open scoped BigOperators Matrix

/-- A concrete bound on each absolute row sum of a finite complex matrix. -/
def RowBound {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℂ) (C : ℝ) : Prop :=
  ∀ i, (∑ j, ‖A i j‖) ≤ C

/-- Exact finite sup norm estimate for multiplication by a matrix. -/
theorem rowBound_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι κ ℂ} {C : ℝ} (hA : RowBound A C) (hC : 0≤C) (v : κ → ℂ) :
    ‖A.mulVec v‖ ≤ C*‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg v))).2
  intro i
  change ‖∑ j, A i j * v j‖ ≤ C*‖v‖
  calc
    _ ≤ ∑ j, ‖A i j * v j‖ := norm_sum_le _ _
    _ = ∑ j, ‖A i j‖ * ‖v j‖ := by simp only [norm_mul]
    _ ≤ ∑ j, ‖A i j‖ * ‖v‖ :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _)
    _ = (∑ j, ‖A i j‖)*‖v‖ := by rw [Finset.sum_mul]
    _ ≤ C*‖v‖ := mul_le_mul_of_nonneg_right (hA i) (norm_nonneg v)

/-- Row-sum norm submultiplicativity, directly for rectangular matrices. -/
theorem rowBound_mul {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
    {A : Matrix ι κ ℂ} {B : Matrix κ τ ℂ} {C D : ℝ}
    (hA : RowBound A C) (hB : RowBound B D) (_hC : 0≤C) (hD : 0≤D) :
    RowBound (A*B) (C*D) := by
  intro i
  calc
    (∑ k, ‖(A*B) i k‖) ≤ ∑ k, ∑ j, ‖A i j‖ * ‖B j k‖ := by
      apply Finset.sum_le_sum
      intro k _
      rw [Matrix.mul_apply]
      simpa only [norm_mul] using (norm_sum_le Finset.univ (fun j => A i j * B j k))
    _ = ∑ j, ∑ k, ‖A i j‖ * ‖B j k‖ := Finset.sum_comm
    _ = ∑ j, ‖A i j‖ * (∑ k, ‖B j k‖) := by
      simp only [Finset.mul_sum]
    _ ≤ ∑ j, ‖A i j‖ * D :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hB j) (norm_nonneg _)
    _ = (∑ j, ‖A i j‖)*D := by rw [Finset.sum_mul]
    _ ≤ C*D := mul_le_mul_of_nonneg_right (hA i) hD

theorem rowBound_add {ι κ : Type*} [Fintype κ]
    {A B : Matrix ι κ ℂ} {C D : ℝ}
    (hA : RowBound A C) (hB : RowBound B D) : RowBound (A+B) (C+D) := by
  intro i
  calc
    (∑ j,‖(A+B) i j‖) ≤ ∑ j, (‖A i j‖+‖B i j‖) :=
      Finset.sum_le_sum fun j _ => norm_add_le _ _
    _ = (∑ j,‖A i j‖)+(∑ j,‖B i j‖) := Finset.sum_add_distrib
    _ ≤ C+D := add_le_add (hA i) (hB i)

theorem rowBound_sub {ι κ : Type*} [Fintype κ]
    {A B : Matrix ι κ ℂ} {C D : ℝ}
    (hA : RowBound A C) (hB : RowBound B D) : RowBound (A-B) (C+D) := by
  intro i
  calc
    (∑ j,‖(A-B) i j‖) ≤ ∑ j, (‖A i j‖+‖B i j‖) :=
      Finset.sum_le_sum fun j _ => norm_sub_le _ _
    _ = (∑ j,‖A i j‖)+(∑ j,‖B i j‖) := Finset.sum_add_distrib
    _ ≤ C+D := add_le_add (hA i) (hB i)

theorem rowBound_identity (ι : Type*) [Fintype ι] [DecidableEq ι] :
    RowBound (1 : Matrix ι ι ℂ) 1 := by
  intro i
  have h (j : ι) : ‖(1 : Matrix ι ι ℂ) i j‖ =
      if i=j then (1:ℝ) else 0 := by
    by_cases hij : i=j <;> simp [Matrix.one_apply,hij]
  simp_rw [h]
  simp

theorem rowBound_sub_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {C : ℝ} (hA : RowBound A C) :
    RowBound (A-1) (C+1) :=
  rowBound_sub hA (rowBound_identity ι)

/-- Any eigenvalue of the matrix is bounded in modulus by an absolute row
sum bound. Use the actual sup norm of an eigenvector, hence no basis choice. -/
private theorem root_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {C : ℝ} (hA : RowBound A C) (hC : 0≤C)
    {z : ℂ} (hz : z ∈ A.charpoly.roots) : ‖z‖≤C := by
  have hr : A.charpoly.IsRoot z :=
    (Polynomial.mem_roots A.charpoly_monic.ne_zero).mp hz
  have hEigen : Module.End.HasEigenvalue (A.mulVecLin : Module.End ℂ (ι → ℂ)) z := by
    apply (Module.End.hasEigenvalue_iff_isRoot_charpoly
      (A.mulVecLin : Module.End ℂ (ι → ℂ)) z).mpr
    rw [Matrix.charpoly_mulVecLin]
    exact hr
  obtain ⟨v,hv⟩ := hEigen.exists_hasEigenvector
  have hv0 : v≠0 := (Module.End.hasEigenvector_iff.mp hv).2
  have hvpos : 0<‖v‖ := norm_pos_iff.mpr hv0
  have hev : A.mulVec v = z • v := by
    simpa only [Matrix.mulVecLin_apply] using hv.apply_eq_smul
  have h := rowBound_mulVec hA hC v
  rw [hev,norm_smul] at h
  exact le_of_mul_le_mul_right h hvpos

/-- A multiset sum of complex numbers of modulus at most C has norm at most
C times the count of its nonzero entries, counting multiplicities. -/
private theorem norm_sum_le_nonzero_count (s : Multiset ℂ) (C : ℝ)
    (h : ∀ z ∈ s, ‖z‖≤C) :
    ‖s.sum‖ ≤ ((s.card-s.count 0 : ℕ):ℝ)*C := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hs : ∀ z ∈ s, ‖z‖≤C := fun z hz => h z (Multiset.mem_cons_of_mem hz)
    have hi := ih hs
    by_cases ha : a=0
    · subst a
      have hc : (0::ₘs).card-(0::ₘs).count 0 = s.card-s.count 0 := by
        simp
      rw [Multiset.sum_cons,zero_add,hc]
      exact hi
    · have hc : (a::ₘs).card-(a::ₘs).count 0 = (s.card-s.count 0)+1 := by
        rw [Multiset.card_cons,Multiset.count_cons_of_ne (Ne.symm ha)]
        have hle := Multiset.count_le_card (0:ℂ) s
        omega
      rw [Multiset.sum_cons,hc,Nat.cast_add,Nat.cast_one]
      calc
        _ ≤ ‖a‖+‖s.sum‖ := norm_add_le _ _
        _ ≤ C+((s.card-s.count 0 : ℕ):ℝ)*C :=
          add_le_add (h a (by simp)) hi
        _ = _ := by ring

/-- Finite complex trace-rank inequality, in the exact kernel-dimension
form needed for norming. There is no diagonalizability or positivity
hypothesis. The root multiplicity of zero is at least the kernel dimension. -/
theorem trace_norm_le_of_kernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (V : Submodule ℂ (ι → ℂ))
    (hker : ∀ v∈V, A.mulVec v=0) {r : ℕ}
    (hr : Fintype.card ι - Module.finrank ℂ V ≤ r) {C : ℝ}
    (hrow : RowBound A C) (hC : 0≤C) :
    ‖A.trace‖ ≤ (r:ℝ)*C := by
  classical
  have hV : V ≤ LinearMap.ker A.mulVecLin := by
    intro v hv
    exact LinearMap.mem_ker.mpr (hker v hv)
  have hzero : Module.finrank ℂ V ≤ A.charpoly.rootMultiplicity 0 := calc
    _ ≤ Module.finrank ℂ (LinearMap.ker A.mulVecLin) := Submodule.finrank_mono hV
    _ ≤ _ := by
      rw [← Module.End.eigenspace_zero (A.mulVecLin : Module.End ℂ (ι → ℂ)),
        ← Matrix.charpoly_mulVecLin]
      exact LinearMap.finrank_eigenspace_le (A.mulVecLin : Module.End ℂ (ι → ℂ)) (0:ℂ)
  have hcount : Module.finrank ℂ V ≤ A.charpoly.roots.count 0 := by
    rw [Polynomial.count_roots]
    exact hzero
  have hcard : A.charpoly.roots.card ≤ Fintype.card ι := by
    simpa only [Matrix.charpoly_natDegree_eq_dim] using Polynomial.card_roots' A.charpoly
  have hnonzero : A.charpoly.roots.card-A.charpoly.roots.count 0 ≤ r := by omega
  rw [Matrix.trace_eq_sum_roots_charpoly]
  exact (norm_sum_le_nonzero_count A.charpoly.roots C
    (fun z hz => root_norm_le A hrow hC hz)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hnonzero) hC)

end ErdosDiscreteNorm
