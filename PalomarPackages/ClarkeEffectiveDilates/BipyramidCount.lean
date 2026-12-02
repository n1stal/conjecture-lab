module
public import BipyramidSections
@[expose] public section
namespace ClarkeDilates
open scoped BigOperators
open PowerSeries
noncomputable section

theorem bipyramid_count {d:ℕ} (V:Finset (Fin d→ℤ)) (v u:Fin d→ℤ) (height:Fin d)
    (hv:v∈V) (hu:u∈V) (hV:∀x∈V,x height=1) (k:ℕ):
    Nat.card (pointsAt (bipyramidVertices V v u) height.castSucc k)=
      Nat.card (pointsAt V height k)+2*∑j∈Finset.range k,Nat.card (pointsAt V height j):=by
  classical
  let : Fintype (band k):=Fintype.ofEquiv _ (bandEquiv k)
  have finiteBase(j:ℕ):Finite (pointsAt V height j):=finite_pointsAt V height hV j
  let (j:ℕ):Fintype (pointsAt V height j):=Fintype.ofFinite _
  let : Finite (pointsAt (bipyramidVertices V v u) height.castSucc k):=
    finite_pointsAt _ _ (bipyramid_heights V v u height hv hu hV) _
  have hh:=Nat.card_congr (sectionEquiv V v u height hv hu hV k)
  rw [←hh,Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp only [←Nat.card_eq_fintype_card]
  have he: (∑ w:band k,Nat.card (pointsAt V height (k-w.val.natAbs))) =
      ∑ x:Unit⊕(Fin k×Bool),Nat.card (pointsAt V height (k-(bandParam k x).val.natAbs)):=by
    apply Fintype.sum_equiv (bandEquiv k).symm
    intro w
    change Nat.card (pointsAt V height (k-w.val.natAbs))=
      Nat.card (pointsAt V height (k-((bandEquiv k) ((bandEquiv k).symm w)).val.natAbs))
    rw [Equiv.apply_symm_apply]
  rw [he,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [Fintype.sum_unique]
  have h0:k-(bandParam k (Sum.inl ())).val.natAbs=k:=by simp [bandParam]
  rw [h0]
  simp_rw [bandParam_height]
  simp only [Fintype.sum_bool]
  simp_rw [←two_mul]
  rw [←Finset.mul_sum,Fin.sum_univ_eq_sum_range (fun j:ℕ=>Nat.card (pointsAt V height j))]

theorem bipyramid_count_series {d:ℕ} (V:Finset (Fin d→ℤ)) (v u:Fin d→ℤ) (height:Fin d)
    (hv:v∈V) (hu:u∈V) (hV:∀x∈V,x height=1):
    (1-X)*actualCount (bipyramidVertices V v u) height.castSucc 1=
      (1+X)*actualCount V height 1:=by
  ext k
  rw [sub_mul,add_mul,one_mul,one_mul,map_sub,map_add]
  cases k with
  | zero =>
    simp only [coeff_zero_eq_constantCoeff,map_mul,constantCoeff_X,zero_mul,sub_zero,add_zero]
    simp [actualCount,bipyramid_count V v u height hv hu hV]
  | succ k =>
    rw [show (X:Series)=X^1 by simp,coeff_X_pow_mul',coeff_X_pow_mul']
    simp only [show 1≤k+1 by omega,ite_true,Nat.add_sub_cancel]
    simp only [actualCount,coeff_mk,Nat.one_mul,bipyramid_count V v u height hv hu hV]
    push_cast
    rw [Finset.sum_range_succ]
    ring

end
end ClarkeDilates
