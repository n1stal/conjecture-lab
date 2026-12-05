module
public import SSCyclePackingSize
public import SSCycleFisher
public import SSCyclePayload

@[expose] public section
namespace SSGraphIntersections
namespace UnionCounterexample
open Finset
open scoped Classical

private lemma pair_same_color {N:ℕ} (col:Edge N→Bool) (b:Bool)
    {a d x y:Fin N} (hxy:x≠y) (hc:col (edge a d)=b)
    (he:({a,d}:Finset (Fin N))={x,y}) : col (edge x y)=b := by
  have hx:x∈({a,d}:Finset (Fin N)) := by rw [he];simp
  have hy:y∈({a,d}:Finset (Fin N)) := by rw [he];simp
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact (hxy rfl).elim
  · exact hc
  · rw [edge_comm];exact hc
  · exact (hxy rfl).elim

/-- A group containing one fixed common labelled cycle is forced to
live at one scale. This lemma bounds a group once that scale is known.
The witness labels are genuine subsets of the witness-index set. -/
theorem cycle_fixed_group_bound {n q:ℕ}
    (A:Fin (cycleN q)→Finset (Fin (cycleSlots q))) (hA:FourSeparated A)
    (col:Edge (cycleN q)→Bool) (b:Bool)
    (hRamsey:∀ C:Finset (Fin (cycleN q)),
      (∀ x∈C,∀ y∈C,x≠y→col (edge x y)=b)→C.card≤cycleSlots q)
    (F:Finset (Graph n))
    (hwidth:∀ G∈F,∀ l,(cycleAtomsAt G l).card≤2)
    (hF:∀ G∈F,∀ H∈F,G≠H→∃ i j:Fin (cycleN q),i≠j ∧
      col (edge i j)=b ∧ CycleShape (cycleLen q) (label A i j) (G∩H)) :
    F.card≤n*n+4 := by
  classical
  by_cases hsmall:F.card≤1
  · omega
  have hlarge : 1<F.card := by omega
  obtain ⟨G,hG⟩:=card_pos.mp (by omega : 0<F.card)
  obtain ⟨H,hH,hne⟩:=Finset.exists_mem_ne hlarge G
  obtain ⟨i,j,_,_,hshape⟩:=hF G hG H hH hne.symm
  have hslots : cycleSlots q≤n := cycleShape_slots_le (cycleLen_inj q) hshape
  have wit (G H:F) (hn:G≠H) :
      ∃ E:Finset (Fin (cycleN q)),E.card=2 ∧
      commonCoordinates A E=cycleOptions (cycleLen q) G.val H.val ∧
      CycleShape (cycleLen q) (commonCoordinates A E) (G.val∩H.val) ∧
      (∀ x y:Fin (cycleN q),x≠y→E={x,y}→col (edge x y)=b) := by
    have hv : G.val≠H.val := fun he=>hn (Subtype.ext he)
    obtain ⟨a,d,had,hcol,hshape'⟩:=hF _ G.property _ H.property hv
    refine ⟨{a,d},Finset.card_pair had,?_,?_,?_⟩
    · rw [commonCoordinates_pair,cycleShape_options hshape']
    · rw [commonCoordinates_pair]
      exact hshape'
    · intro x y hxy he
      exact pair_same_color col b hxy hcol he
  let pay (G H:F):Finset (Fin (cycleN q)) :=
    if hn:G≠H then (wit G H hn).choose else ∅
  have paySpec (G H:F) (hn:G≠H) :
      (pay G H).card=2 ∧
      commonCoordinates A (pay G H)=cycleOptions (cycleLen q) G.val H.val ∧
      CycleShape (cycleLen q) (commonCoordinates A (pay G H)) (G.val∩H.val) ∧
      (∀ x y:Fin (cycleN q),x≠y→pay G H={x,y}→col (edge x y)=b) := by
    simpa only [pay,dite_eq_left hn] using (wit G H hn).choose_spec
  have htwo (G H:F) (hn:G≠H) : (pay G H).card=2 := (paySpec G H hn).1
  have hsym (G H:F) : pay G H=pay H G := by
    by_cases he:G=H
    · subst H; rfl
    · have he' : H≠G := fun h=>he h.symm
      apply commonCoordinates_injective hA (by rw [htwo G H he]; decide)
          (by rw [htwo H G he']; decide)
      rw [(paySpec G H he).2.1,(paySpec H G he').2.1,cycleOptions_symm]
  have htri (G H K:F) (hn1:G≠H) (hn2:G≠K) (hn3:H≠K) :
      pay G H ∪ pay G K=pay G H ∪ pay H K ∧
      pay G H ∪ pay H K=pay G K ∪ pay H K := by
    have hopt := cycleOptions_triangle (cycleLen q) G.val H.val K.val
      (hwidth _ G.property) (hwidth _ H.property) (hwidth _ K.property)
    have hu (E D:Finset (Fin (cycleN q))) (hE:E.card=2) (hD:D.card=2) :
        (E∪D).card≤4 := by
      have hh:=Finset.card_union_le E D
      omega
    constructor
    · apply commonCoordinates_injective hA (hu _ _ (htwo G H hn1) (htwo G K hn2))
          (hu _ _ (htwo G H hn1) (htwo H K hn3))
      rw [commonCoordinates_union,commonCoordinates_union,
        (paySpec G H hn1).2.1,(paySpec G K hn2).2.1,(paySpec H K hn3).2.1]
      exact hopt.1
    · apply commonCoordinates_injective hA (hu _ _ (htwo G H hn1) (htwo H K hn3))
          (hu _ _ (htwo G K hn2) (htwo H K hn3))
      rw [commonCoordinates_union,commonCoordinates_union,
        (paySpec G H hn1).2.1,(paySpec G K hn2).2.1,(paySpec H K hn3).2.1]
      exact hopt.2
  have hclass := cycle_payload_bound pay col b hsym htwo htri
      (fun G H hn=> (paySpec G H hn).2.2.2) hRamsey
  rcases hclass with ⟨E,hE⟩|hc
  · let k : ℕ := ∑ j:Fin (cycleSlots q),
          (if j∈commonCoordinates A E then 2 else 1)*cycleLen q j
    have hconst : ∀ G∈F,∀ H∈F,G≠H→(G∩H).card=k := by
      intro G hG' H hH' hn
      let G' : F := ⟨G,hG'⟩
      let H' : F := ⟨H,hH'⟩
      have hn' : G'≠H' := fun he=>hn (congrArg Subtype.val he)
      have hs := (paySpec G' H' hn').2.2.1
      rw [hE G' H' hn'] at hs
      exact cycleShape_edge_card (cycleLen_inj q) hs
    have hh:=constant_intersection_card F k hconst
    have hc' : Fintype.card (Edge n)=n*n := by simp [Edge]
    rw [hc'] at hh
    omega
  · rw [Fintype.card_coe] at hc
    have hmax : max 4 (cycleSlots q)≤n*n+4 := by
      apply max_le
      · omega
      · have hn : n≤n*n+4 := by nlinarith
        exact hslots.trans hn
    exact hc.trans hmax

end UnionCounterexample
end SSGraphIntersections
#print axioms SSGraphIntersections.UnionCounterexample.cycle_fixed_group_bound
