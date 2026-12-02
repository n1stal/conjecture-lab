module
public import MixedGridLaw
public import ConstructiveLaws
@[expose] public section
open Set Filter MeasureTheory Metric Topology Module
namespace EhrhartCluster
theorem tor_layer_real_iff (a:ℤ)(y:ℝ):
    (y:UnitAddCircle)∈torLayer a ↔ ∃j:ℤ,(j:ℝ)=(a.natAbs:ℝ)*y:=by
  change a • (y:UnitAddCircle)=0 ↔ _
  rw [←natAbs_nsmul_eq_zero,←AddCircle.coe_nsmul,AddCircle.coe_eq_zero_iff]
  simp [nsmul_eq_mul,zsmul_eq_mul]
noncomputable def layerEquivZMod (a:ℤ)(ha:a≠0):ZMod a.natAbs ≃ torLayer a:=by
  let _:NeZero a.natAbs:=⟨Int.natAbs_ne_zero.mpr ha⟩
  let f:ZMod a.natAbs→torLayer a:=fun x=>⟨ZMod.toAddCircle x,by
    change a • ZMod.toAddCircle x=0
    apply natAbs_nsmul_eq_zero.mp
    rw [←map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul,map_zero]⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y he
    exact ZMod.toAddCircle_injective _ (congrArg Subtype.val he)
  · intro x
    let y:ℝ:=(AddCircle.equivIoc 1 0 x.val).val
    have e:(y:UnitAddCircle)=x.val:=AddCircle.coe_equivIoc
    obtain ⟨j,hj⟩:=(tor_layer_real_iff a y).mp (e.symm ▸ x.property)
    refine ⟨(j:ZMod a.natAbs),Subtype.ext ?_⟩
    change ZMod.toAddCircle _=x.val
    rw [ZMod.toAddCircle_intCast,←e,hj,mul_div_cancel_left₀ _ (show (a.natAbs:ℝ)≠0 by exact_mod_cast Int.natAbs_ne_zero.mpr ha)]
theorem layer_card (a:ℤ)(ha:a≠0):Nat.card (torLayer a)=a.natAbs:=by
  let _:NeZero a.natAbs:=⟨Int.natAbs_ne_zero.mpr ha⟩
  rw [←Nat.card_congr (layerEquivZMod a ha),Nat.card_eq_fintype_card,ZMod.card]
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {M:Submodule ℤ (ι→ℤ)}{r:ℕ}
omit [Fintype ι] [DecidableEq ι] in
theorem base_card_product (s:Basis.SmithNormalForm M ι r):
    Nat.card (baseLayers s)=∏j,(s.a j).natAbs:=by
  have hh(j:Fin r):Finite (torLayer (s.a j)):=finite_torLayer _ (smith_coeff_ne_zero s j)
  rw [show baseLayers s=∀j:Fin r,torLayer (s.a j) from rfl,Nat.card_pi]
  exact Finset.prod_congr rfl fun j _=>layer_card _ (smith_coeff_ne_zero s j)
#print axioms base_card_product
end EhrhartCluster
