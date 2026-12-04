module
public import A38Proof.ChebModel
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section
open Polynomial
open scoped BigOperators
namespace A38
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section
abbrev Phase (m:ℕ) := Fin (m+1)→ℝ

def synthPoly (m:ℕ) (c:Phase m) : ℝ[X] :=
  ∑ j, c j • chebBasis j.val
theorem synthPoly_degree (m:ℕ) (c:Phase m) :
    (synthPoly m c).natDegree≤m := by
  apply Polynomial.natDegree_le_of_degree_le
  apply (Polynomial.degree_sum_le _ _).trans
  apply Finset.sup_le
  intro j _
  apply (Polynomial.degree_smul_le _ _).trans
  rw [chebBasis_eq,Polynomial.Chebyshev.degree_T,Int.natAbs_natCast]
  exact_mod_cast Nat.le_of_lt_succ j.isLt

theorem synthPoly_eval (m:ℕ) (c:Phase m) (θ:ℝ) :
    (synthPoly m c).eval (Real.cos (2*θ))=synth m c θ := by
  simp only [synthPoly,synth,eval_finset_sum,eval_real_smul,chebBasis_eq,
    Polynomial.Chebyshev.T_real_cos,Int.cast_natCast]
  apply Finset.sum_congr rfl
  intro j _
  congr 2
  ring

def sampleT (m:ℕ) (j:Fin (m+1)) : ℝ := (j.val:ℝ)/(m+1)
def sampleTheta (m:ℕ) (j:Fin (m+1)) : ℝ := Real.arccos (sampleT m j)/2

theorem sampleT_inj (m:ℕ) : Function.Injective (sampleT m) := by
  intro i j h
  have hn:(m:ℝ)+1≠0:=by positivity
  have h' : (i.val:ℝ)=(j.val:ℝ) := (div_left_inj₀ hn).mp h
  exact Fin.ext (by exact_mod_cast h')

theorem sample_cos (m:ℕ) (j:Fin (m+1)) :
    Real.cos (2*sampleTheta m j)=sampleT m j := by
  have hn:0<(m:ℝ)+1:=by positivity
  have h0:0≤sampleT m j:=by unfold sampleT; positivity
  have h1:sampleT m j≤1:=by
    unfold sampleT
    apply (div_le_one hn).mpr
    exact_mod_cast Nat.le_succ_of_le (Nat.le_of_lt_succ j.isLt)
  rw [show 2*sampleTheta m j=Real.arccos (sampleT m j) by unfold sampleTheta; ring]
  exact Real.cos_arccos (by linarith) h1

def samplingLin (m:ℕ) : Phase m→ₗ[ℝ] Phase m where
  toFun c j:=synth m c (sampleTheta m j)
  map_add' a b:=by
    funext j
    simp [synth,add_mul,Finset.sum_add_distrib]
  map_smul' r c:=by
    funext j
    simp only [synth,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem sampling_inj (m:ℕ) : Function.Injective (samplingLin m) := by
  intro a b h
  have hp : synthPoly m a=synthPoly m b := by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ (sampleT_inj m)
    · intro j
      rw [←sample_cos,synthPoly_eval,synthPoly_eval]
      exact congrFun h j
    · simp only [Fintype.card_fin]
      exact Nat.lt_succ_of_le (max_le (synthPoly_degree m a) (synthPoly_degree m b))
  apply synth_injective m a b
  intro θ
  rw [←synthPoly_eval,←synthPoly_eval,hp]

def samplingEquiv (m:ℕ) : Phase m≃ₗ[ℝ] Phase m :=
  LinearEquiv.ofBijective (samplingLin m)
    ⟨sampling_inj m,LinearMap.injective_iff_surjective.mp (sampling_inj m)⟩

def sampleCLM (m:ℕ) : Phase m→L[ℝ]Phase m :=
  (samplingLin m).toContinuousLinearMap

def sampleInv (m:ℕ) : Phase m→L[ℝ]Phase m :=
  (samplingEquiv m).symm.toLinearMap.toContinuousLinearMap

@[simp] theorem sampleInv_cancel (m:ℕ) (v:Phase m) :
    sampleInv m (sampleCLM m v)=v := by
  exact (samplingEquiv m).symm_apply_apply v

def sampleResponse (m:ℕ) (φ:Phase m) : Phase m :=
  fun j=>response m (sampleTheta m j) (extend φ)

theorem sampleResponse_eq (m:ℕ) (φ:Phase m) :
    sampleResponse m φ=sampleCLM m (coeffMap m φ) := by
  funext j
  exact (coeffMap_response m φ (sampleTheta m j)).symm

theorem coeffMap_from_samples (m:ℕ) :
    coeffMap m=fun φ=>sampleInv m (sampleResponse m φ) := by
  funext φ
  rw [sampleResponse_eq,sampleInv_cancel]

#print axioms coeffMap_from_samples
end
end A38
