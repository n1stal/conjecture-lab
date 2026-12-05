module
public import NormingBase
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Algebra.Polynomial.Eval.SMul

@[expose] public section
noncomputable section

namespace ErdosDiscreteNorm
open Polynomial Finset
open scoped BigOperators Matrix

/-! Finite scalar Hahn--Banach recovery. The polynomial subspace need not be
finite-dimensional or injectively sampled a priori: the actual norming inequality
is sufficient to descend the target evaluation to the range of the sampling map. -/

private def sampleLinear {N : ℕ} (g : ModeKind) (nodes : Fin N → ℝ)
    (X : Submodule ℂ (Polynomial ℂ)) : X →ₗ[ℂ] (Fin N → ℂ) where
  toFun P := sampleVec g nodes (P : Polynomial ℂ)
  map_add' P Q := by
    funext i
    simp [sampleVec]
  map_smul' c P := by
    funext i
    simp [sampleVec]

/-- A complex linear functional on the finite sup-norm space is exactly the
sum of its coordinate coefficients, and the sum of their absolute values is
bounded by its operator norm. -/
private theorem coordinateFunctional {N : ℕ} (F : StrongDual ℂ (Fin N → ℂ)) :
    ∃ a : Fin N → ℂ, (∑ i, ‖a i‖) ≤ ‖F‖ ∧
      ∀ v : Fin N → ℂ, F v = ∑ i, a i * v i := by
  classical
  let a (i : Fin N) : ℂ := F (Pi.single i 1)
  have heval (v : Fin N → ℂ) : F v = ∑ i, a i * v i := by
    have hv : (∑ i : Fin N, v i • Pi.single i (1:ℂ)) = v := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    calc
      F v = F (∑ i : Fin N, v i • Pi.single i (1:ℂ)) := congrArg F hv.symm
      _ = ∑ i, a i * v i := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul]
        simp [a,smul_eq_mul,mul_comm]
  -- The phase of each coordinate is chosen separately to make the corresponding
  -- product a nonnegative real; this is valid even when the coefficient is zero.
  let w (i : Fin N) : ℂ := Classical.choose (Complex.exists_norm_eq_mul_self (a i))
  have hwNorm (i : Fin N) : ‖w i‖ = 1 :=
    (Classical.choose_spec (Complex.exists_norm_eq_mul_self (a i))).1
  have hwEq (i : Fin N) : a i * w i = (‖a i‖ : ℂ) := by
    rw [mul_comm]
    exact (Classical.choose_spec (Complex.exists_norm_eq_mul_self (a i))).2.symm
  have hw : ‖w‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
      (fun i => (hwNorm i).le)
  have hF : F w = ((∑ i : Fin N, ‖a i‖ : ℝ):ℂ) := by
    rw [heval]
    push_cast
    exact Finset.sum_congr rfl fun i _ => hwEq i
  have hle : ‖F w‖ ≤ ‖F‖ := calc
    _ ≤ ‖F‖*‖w‖ := F.le_opNorm w
    _ ≤ ‖F‖*1 := mul_le_mul_of_nonneg_left hw (norm_nonneg _)
    _ = _ := mul_one _
  have hnonneg : 0 ≤ ∑ i : Fin N, ‖a i‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  rw [hF, Complex.norm_of_nonneg hnonneg] at hle
  exact ⟨a,hle,heval⟩

/-- One target angular evaluation has an actual recovery row with exact
coefficient absolute sum bound K. -/
private theorem one_recovery_row {N : ℕ} (g : ModeKind) (nodes : Fin N → ℝ)
    (X : Submodule ℂ (Polynomial ℂ)) (K : ℝ)
    (hK : NormingBound g nodes X K) (hK0 : 0 ≤ K) (t : ℝ) :
    ∃ a : Fin N → ℂ, (∑ i, ‖a i‖) ≤ K ∧
      ∀ P : X, (∑ i, a i * sampleVec g nodes (P : Polynomial ℂ) i) =
        (P : Polynomial ℂ).eval (point g t) := by
  classical
  let S : X →ₗ[ℂ] (Fin N → ℂ) := sampleLinear g nodes X
  let L : X →ₗ[ℂ] ℂ := (Polynomial.leval (point g t)).comp X.subtype
  have hker : LinearMap.ker S ≤ LinearMap.ker L := by
    intro P hP
    have hs : sampleVec g nodes (P : Polynomial ℂ) = 0 :=
      LinearMap.mem_ker.mp hP
    have hh := hK P t
    rw [hs,norm_zero,mul_zero] at hh
    have hv : (P : Polynomial ℂ).eval (point g t) = 0 :=
      norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))
    exact LinearMap.mem_ker.mpr hv
  let L' : S.range →ₗ[ℂ] ℂ :=
    (S.ker.liftQ L hker).comp S.quotKerEquivRange.symm.toLinearMap
  have hL' (P : X) (hP : S P ∈ S.range) : L' ⟨S P,hP⟩ = L P := by
    change (S.ker.liftQ L hker) (S.quotKerEquivRange.symm ⟨S P,hP⟩) = L P
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  have hb (v : S.range) : ‖L' v‖ ≤ K*‖v‖ := by
    obtain ⟨P,hP⟩ := LinearMap.mem_range.mp v.property
    have heq : v = ⟨S P,LinearMap.mem_range_self S P⟩ := Subtype.ext hP.symm
    rw [heq,hL']
    exact hK P t
  let l : StrongDual ℂ S.range := L'.mkContinuous K hb
  obtain ⟨F,hF,hNorm⟩ := exists_extension_norm_eq S.range l
  have hFnorm : ‖F‖ ≤ K := by
    rw [hNorm]
    exact LinearMap.mkContinuous_norm_le L' hK0 hb
  obtain ⟨a,ha,heval⟩ := coordinateFunctional F
  refine ⟨a,ha.trans hFnorm,?_⟩
  intro P
  calc
    (∑ i, a i * sampleVec g nodes (P : Polynomial ℂ) i) = F (S P) :=
      (heval (S P)).symm
    _ = l (⟨S P,LinearMap.mem_range_self S P⟩ : S.range) :=
      hF (⟨S P,LinearMap.mem_range_self S P⟩ : S.range)
    _ = L P := hL' P _
    _ = (P : Polynomial ℂ).eval (point g t) := rfl

/-- Finite recovery on the auxiliary uniform grid by a single matrix of
actual complex scalar coefficients. Every row is bounded in the true ℓ¹ norm,
and all input polynomials in the native submodule are reproduced exactly. -/
theorem exists_recovery_rows {N M : ℕ} (g : ModeKind) (nodes : Fin N → ℝ)
    (X : Submodule ℂ (Polynomial ℂ)) (K : ℝ)
    (hK : NormingBound g nodes X K) (hK0 : 0 ≤ K) :
    ∃ A : Matrix (Fin M) (Fin N) ℂ,
      (∀ a, ∑ i, ‖A a i‖ ≤ K) ∧
      ∀ P : X, A.mulVec (sampleVec g nodes (P : Polynomial ℂ)) =
        fun a => (P : Polynomial ℂ).eval (point g (gridAngle M a)) := by
  classical
  let A : Matrix (Fin M) (Fin N) ℂ := fun a =>
    Classical.choose (one_recovery_row g nodes X K hK hK0 (gridAngle M a))
  refine ⟨A,?_,?_⟩
  · intro a
    exact (Classical.choose_spec (one_recovery_row g nodes X K hK hK0 (gridAngle M a))).1
  · intro P
    funext a
    exact (Classical.choose_spec
      (one_recovery_row g nodes X K hK hK0 (gridAngle M a))).2 P

end ErdosDiscreteNorm
