module
public import IntervalDiscrepancy
@[expose] public section
open Set Finset MeasureTheory
namespace BraunQuestion
theorem compact_real_eq_Icc (s:Set ℝ)(cp:IsCompact s)(cv:Convex ℝ s)(ne:s.Nonempty):
    s=Set.Icc (sInf s) (sSup s) := by
  have a:=cp.sInf_mem ne
  have b:=cp.sSup_mem ne
  refine subset_antisymm ?_ (cv.ordConnected.out a b)
  intro x hx
  exact ⟨csInf_le cp.bddBelow hx,le_csSup cp.bddAbove hx⟩
theorem compact_real_discrepancy (s:Set ℝ)(cp:IsCompact s)(cv:Convex ℝ s):
    |(Nat.card {z:ℤ // (z:ℝ)∈s}:ℝ)-volume.real s|≤1 := by
  by_cases ne:s.Nonempty
  · rw [compact_real_eq_Icc s cp cv ne]
    exact interval_discrepancy (csInf_le cp.bddBelow (cp.sSup_mem ne))
  · have E:s=∅:=Set.not_nonempty_iff_eq_empty.mp ne
    subst s
    let _ : IsEmpty {z:ℤ // (z:ℝ)∈(∅:Set ℝ)} := ⟨fun z=>z.property⟩
    simp
theorem compact_unit_discrepancy (s:Set (Unit→ℝ))(cp:IsCompact s)(cv:Convex ℝ s):
    |(Nat.card {z:Unit→ℤ // castZ z∈s}:ℝ)-volume.real s|≤1 := by
  let ev : (Unit→ℝ)→ₗ[ℝ]ℝ :=
    {toFun:=fun x=>x (),map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl}
  have hE:⇑(MeasurableEquiv.funUnique Unit ℝ)=ev:=rfl
  have hV:volume.real (ev '' s)=volume.real s:=by
    rw [←hE]
    have H:=(volume_preserving_funUnique Unit ℝ).measure_preimage_equiv (MeasurableEquiv.funUnique Unit ℝ '' s)
    rw [Set.preimage_image_eq _ (MeasurableEquiv.funUnique Unit ℝ).injective] at H
    exact congrArg ENNReal.toReal H.symm
  let e:{z:Unit→ℤ // castZ z∈s} ≃ {z:ℤ // (z:ℝ)∈ev '' s} :=
    { toFun:=fun z=>⟨z.val (),⟨castZ z.val,z.property,rfl⟩⟩
      invFun:=fun z=>⟨fun _=>z.val,by
        obtain ⟨x,hx,he⟩:=z.property
        have eq:castZ (fun _:Unit=>z.val)=x:=by
          funext u;cases u;exact he.symm
        rw [eq];exact hx⟩
      left_inv:=fun z=>Subtype.ext (funext fun u=>by cases u;rfl)
      right_inv:=fun _=>rfl }
  rw [Nat.card_congr e,←hV]
  exact compact_real_discrepancy _ (cp.image (continuous_apply ())) (cv.linear_image ev)
#print axioms compact_unit_discrepancy
end BraunQuestion
