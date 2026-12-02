module
public import MomentRegularity
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
namespace WangMomentSharp
open Set Finset Matrix Filter Topology
noncomputable section
set_option linter.unusedSectionVars false

def pivotMoments {k:ℕ}(r:Fin k→ℝ):Fin k→ℝ:=
  fun i=>∑j,r j^(2*i.val+3)

def pivotJacMatrix {k:ℕ}(r:Fin k→ℝ):Matrix (Fin k) (Fin k) ℝ:=
  Matrix.of fun i j=>((2*i.val+3:ℕ):ℝ)*r j^(2*i.val+2)

def pivotJac {k:ℕ}(r:Fin k→ℝ):(Fin k→ℝ)→L[ℝ](Fin k→ℝ):=
  ContinuousLinearMap.pi fun i=>∑j,(((2*i.val+3:ℕ):ℝ)*r j^(2*i.val+2)) •
    ContinuousLinearMap.proj j

lemma pivotJac_apply {k:ℕ}(r v:Fin k→ℝ)(i:Fin k):
    pivotJac r v i=∑j,((2*i.val+3:ℕ):ℝ)*r j^(2*i.val+2)*v j:=by
  unfold pivotJac
  simp

lemma pivotJac_mulVec {k:ℕ}(r v:Fin k→ℝ):pivotJac r v=(pivotJacMatrix r).mulVec v:=by
  funext i
  simp [pivotJac_apply,pivotJacMatrix,Matrix.mulVec,dotProduct]

theorem pivotJac_det_ne_zero {k:ℕ}(r:Fin k→ℝ)(hr:∀i,r i≠0)
    (hi:Function.Injective (fun i=>r i^2)) : (pivotJacMatrix r).det≠0:=by
  let A:Matrix (Fin k) (Fin k) ℝ:=Matrix.diagonal fun i=>((2*i.val+3:ℕ):ℝ)
  let B:= (Matrix.vandermonde (fun i=>r i^2)).transpose
  let C:Matrix (Fin k) (Fin k) ℝ:=Matrix.diagonal fun i=>r i^2
  have hmat:pivotJacMatrix r=A*B*C:=by
    ext i j
    simp [A,B,C,pivotJacMatrix,Matrix.vandermonde,Matrix.diagonal_mul,Matrix.mul_diagonal,
      ←pow_mul,pow_add]
    ring
  rw [hmat,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  apply mul_ne_zero
  · apply mul_ne_zero
    · change (Matrix.diagonal _).det≠0
      rw [Matrix.det_diagonal]
      exact prod_ne_zero_iff.mpr (fun i _=>by positivity)
    · exact Matrix.det_vandermonde_ne_zero_iff.mpr hi
  · change (Matrix.diagonal _).det≠0
    rw [Matrix.det_diagonal]
    exact prod_ne_zero_iff.mpr (fun i _=>pow_ne_zero _ (hr i))

theorem pivotJac_bijective {k:ℕ}(r:Fin k→ℝ)(hr:∀i,r i≠0)
    (hi:Function.Injective (fun i=>r i^2)):Function.Bijective (pivotJac r):=by
  have hu:IsUnit (pivotJacMatrix r):=(Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (pivotJac_det_ne_zero r hr hi))
  have he:(pivotJac r: (Fin k→ℝ)→Fin k→ℝ)=(pivotJacMatrix r).mulVec:=funext (pivotJac_mulVec r)
  rw [he]
  exact ⟨Matrix.mulVec_injective_iff_isUnit.mpr hu,Matrix.mulVec_surjective_iff_isUnit.mpr hu⟩

def pivotJacEquiv {k:ℕ}(r:Fin k→ℝ)(hr:∀i,r i≠0)
    (hi:Function.Injective (fun i=>r i^2)):(Fin k→ℝ)≃L[ℝ](Fin k→ℝ):=
  (LinearEquiv.ofBijective (pivotJac r).toLinearMap (pivotJac_bijective r hr hi)).toContinuousLinearEquiv

theorem pivotMoments_hasFDerivAt {k:ℕ}(r:Fin k→ℝ):
    HasFDerivAt pivotMoments (pivotJac r) r:=by
  unfold pivotJac
  apply hasFDerivAt_pi.mpr
  intro i
  unfold pivotMoments
  apply HasFDerivAt.fun_sum
  intro j hj
  convert ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin k=>ℝ) j).hasFDerivAt (x:=r)).pow (2*i.val+3) using 1
  all_goals first | rfl | (rw [nsmul_eq_mul,show 2*i.val+3-1=2*i.val+2 by omega];rfl)

theorem pivotMoments_contDiff {k:ℕ} :
    ContDiff ℝ 2 (@pivotMoments k):=by
  unfold pivotMoments
  fun_prop

#print axioms pivotJac_det_ne_zero
#print axioms pivotMoments_hasFDerivAt
end
end WangMomentSharp
