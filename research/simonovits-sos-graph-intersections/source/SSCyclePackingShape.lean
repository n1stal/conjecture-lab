module
public import SSCyclePackingOptions
public import SSCycleShapeBase

@[expose] public section
namespace SSGraphIntersections
namespace UnionCounterexample
open Finset
open scoped Classical

theorem cycleShape_options {s n:ℕ} {ell:Fin s→ℕ} {T:Finset (Fin s)}
    {G H:Graph n} (h:CycleShape ell T (G∩H)) :
    cycleOptions ell G H=T := by
  classical
  ext j
  rw [mem_cycleOptions,h.2.2.2.1]
  split_ifs <;> simp_all

theorem cycleShape_width {s n:ℕ} {ell:Fin s→ℕ} {T:Finset (Fin s)}
    {G:Graph n} (h:CycleShape ell T G) (k:ℕ) :
    (cycleAtomsAt G k).card≤2 := by
  classical
  by_cases hk : ∃ j,ell j=k
  · obtain ⟨j,rfl⟩:=hk
    rw [h.2.2.2.1]
    split_ifs <;> decide
  · have he : cycleAtomsAt G k=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro C hc
      have hc' := mem_cycleAtomsAt.mp hc
      obtain ⟨j,hj⟩:=h.2.2.2.2 C (mem_cycleAtoms.mpr ⟨hc'.1,hc'.2.1⟩)
      exact hk ⟨j,hj.symm.trans hc'.2.2⟩
    rw [he]
    simp

/-- All prescribed lengths really appear; their count is at most the
number of vertices in a maximum-degree-two realized target. -/
theorem cycleShape_slots_le {s n:ℕ} {ell:Fin s→ℕ} {T:Finset (Fin s)}
    {G:Graph n} (hi:Function.Injective ell) (h:CycleShape ell T G) : s≤n := by
  classical
  let pick (j:Fin s):= (cycleShape_count_pos h j).choose
  have hp (j:Fin s) : pick j∈cycleAtomsAt G (ell j) :=
    (cycleShape_count_pos h j).choose_spec
  let f : Fin s→cycleAtoms G := fun j=>⟨pick j,(mem_filter.mp (hp j)).1⟩
  have hfi : Function.Injective f := by
    intro a b he
    apply hi
    have hv : pick a=pick b := congrArg Subtype.val he
    have ha: (osupp (pick a)).card=ell a := (mem_cycleAtomsAt.mp (hp a)).2.2
    have hb: (osupp (pick b)).card=ell b := (mem_cycleAtomsAt.mp (hp b)).2.2
    rw [hv] at ha
    exact ha.symm.trans hb
  have hh:=Fintype.card_le_of_injective f hfi
  simp only [Fintype.card_fin,Fintype.card_coe] at hh
  exact hh.trans (cycleAtoms_card h.2.1)

/-- A nonempty common labelled atom determines the scale of a target
uniquely, independent of the identity of any witness rows. -/
theorem cycleAllowed_same_scale {A:∀q,Fin (cycleN q)→Finset (Fin (cycleSlots q))}
    {col:∀q,Edge (cycleN q)→Bool} {b:Bool} {n:ℕ} {G H C:Graph n}
    {q : ℕ} {T : Finset (Fin (cycleSlots q))}
    (hG:CycleShape (cycleLen q) T G) (hcG:C∈cycleAtoms G)
    (hH:CycleAllowed A col b H) (hcH:C∈cycleAtoms H) :
    ∃ i j : Fin (cycleN q),i≠j ∧ col q (edge i j)=b ∧
      CycleShape (cycleLen q) (label (A q) i j) H := by
  obtain ⟨r,i,j,hij,hcol,hshape⟩:=hH
  obtain ⟨a,ha⟩:=hG.2.2.2.2 C hcG
  obtain ⟨d,hd⟩:=hshape.2.2.2.2 C hcH
  have he:q=r := cycleLen_scale_unique (ha.symm.trans hd)
  subst r
  exact ⟨i,j,hij,hcol,hshape⟩

end UnionCounterexample
end SSGraphIntersections
#print axioms SSGraphIntersections.UnionCounterexample.cycleShape_slots_le
#print axioms SSGraphIntersections.UnionCounterexample.cycleAllowed_same_scale
