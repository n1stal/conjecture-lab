module
public import DirectUpper
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
@[expose] public section
namespace QDirectSum
noncomputable section
open Set Submodule Module Matrix QFreeProduct QMatroidConnectivity
set_option linter.unusedSectionVars false
universe u
variable {F K:Type u}[hFieldF:Field F][hFieldK:Field K] {V W:Type*}
variable [hAddV:AddCommGroup V][hModuleFV:Module F V][hDimFV:FiniteDimensional F V]
variable [hAddW:AddCommGroup W][hModuleFW:Module F W][hDimFW:FiniteDimensional F W]
variable {f:F→+*K} {r s:ℕ}

abbrev RowFeature (K V:Type*) (r:ℕ) := (Fin r→V)→K

/-- Tensor of the r individual row evaluation functions, on the finite
base-field vector set. It retains all mixed determinant information. -/
def rowFeature (A:V→ₛₗ[f](Fin r→K)):RowFeature K V r :=
  fun p=>∏i:Fin r,A (p i) i

abbrev RowIndex (r s:ℕ) := Fin r⊕Fin s

def mixedMatrix (a:V→ₛₗ[f](Fin r→K))(b:W→ₛₗ[f](Fin s→K))
    (v:RowIndex r s→V×W):Matrix (RowIndex r s) (RowIndex r s) K :=
  Matrix.of fun i j=>Sum.elim (fun k=>a (v i).1 k) (fun k=>b (v i).2 k) j

def leftTuple (v:RowIndex r s→V×W)(π:Equiv.Perm (RowIndex r s)):Fin r→V :=
  fun i=>(v (π (Sum.inl i))).1

def rightTuple (v:RowIndex r s→V×W)(π:Equiv.Perm (RowIndex r s)):Fin s→W :=
  fun i=>(v (π (Sum.inr i))).2

def mixedForm (v:RowIndex r s→V×W) :
    RowFeature K V r→ₗ[K]RowFeature K W s→ₗ[K]K :=
  LinearMap.mk₂ K
    (fun x y=>∑π:Equiv.Perm (RowIndex r s),
      ((Equiv.Perm.sign π:ℤˣ):ℤ) • (x (leftTuple v π)*y (rightTuple v π)))
    (by intro x x' y; simp [Pi.add_apply,add_mul,smul_add,Finset.sum_add_distrib])
    (by intro c x y; simp [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,zsmul_eq_mul]; apply Finset.sum_congr rfl; intro i hi; ring)
    (by intro x y y'; simp [Pi.add_apply,mul_add,smul_add,Finset.sum_add_distrib])
    (by intro c x y; simp [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,zsmul_eq_mul]; apply Finset.sum_congr rfl; intro i hi; ring)

theorem mixedForm_apply (v:RowIndex r s→V×W)
    (x:RowFeature K V r)(y:RowFeature K W s):
    mixedForm v x y=∑π:Equiv.Perm (RowIndex r s),
      ((Equiv.Perm.sign π:ℤˣ):ℤ) • (x (leftTuple v π)*y (rightTuple v π)) := rfl

theorem mixedForm_features (a:V→ₛₗ[f](Fin r→K))(b:W→ₛₗ[f](Fin s→K))
    (v:RowIndex r s→V×W):
    mixedForm v (rowFeature a) (rowFeature b) = (mixedMatrix a b v).det := by
  rw [mixedForm_apply,Matrix.det_apply]
  apply Finset.sum_congr rfl
  intro π hπ
  rw [Fintype.prod_sum_type]
  rfl

/-- Full determinant tests are precisely full represented rank on a spanning
family of r+s base-field vectors. -/
theorem mixedMatrix_det_iff_rank (a:V→ₛₗ[f](Fin r→K))(b:W→ₛₗ[f](Fin s→K))
    (U:Submodule F (V×W))(v:RowIndex r s→V×W)(hv:span F (range v)=U):
    (mixedMatrix a b v).det≠0 ↔ dim (semilinearImage (pairMap a b) U)=r+s := by
  let L:((Fin r→K)×(Fin s→K))≃ₗ[K](RowIndex r s→K):=
    (LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin s) K K).symm
  let u:RowIndex r s→((Fin r→K)×(Fin s→K)):=fun i=>pairMap a b (v i)
  have hm:(mixedMatrix a b v).det≠0↔LinearIndependent K (L∘u):=by
    rw [←isUnit_iff_ne_zero,←Matrix.isUnit_iff_isUnit_det]
    exact Matrix.linearIndependent_row_iff_isUnit.symm
  rw [hm]
  have hli:LinearIndependent K (L∘u) ↔ LinearIndependent K u :=
    L.toLinearMap.linearIndependent_iff_of_disjoint (by rw [LinearMap.ker_eq_bot.mpr L.injective]; exact disjoint_bot_right)
  rw [hli]
  have he:span K (range u)=semilinearImage (pairMap a b) U:=by
    unfold semilinearImage
    rw [←hv,semilinear_span_image]
    exact congrArg (span K) (Set.range_comp _ _)
  rw [linearIndependent_iff_card_eq_finrank_span]
  unfold Set.finrank
  rw [he]
  simp [QMatroidConnectivity.dim,eq_comm]

#print axioms mixedForm_features
#print axioms mixedMatrix_det_iff_rank
end
end QDirectSum
