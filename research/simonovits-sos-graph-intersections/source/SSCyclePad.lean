module
public import SSCycleFinal

@[expose] public section
namespace SSGraphIntersections.UnionCounterexample
open Finset
open scoped Classical

lemma oscMap_inter_valid {n m:ℕ} (f:Vtx n↪Vtx m) {G H:Graph n}
    (hg:Valid G) (hh:Valid H) : oscMap f (G∩H)=oscMap f G∩oscMap f H := by
  ext e
  constructor
  · intro he
    obtain ⟨a,ha,rfl⟩:=mem_image.mp he
    exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_inter.mp ha).1,mem_image_of_mem _ (mem_inter.mp ha).2⟩
  · intro he
    obtain ⟨a,ha,hea⟩:=mem_image.mp (mem_inter.mp he).1
    obtain ⟨b,hb,heb⟩:=mem_image.mp (mem_inter.mp he).2
    have hv:Valid (G∪H) := by
      intro c hc
      rcases mem_union.mp hc with hc|hc
      · exact hg c hc
      · exact hh c hc
    have hab:=oscMapEdge_injOn f hv (show a∈G∪H from mem_union.mpr (Or.inl ha))
      (show b∈G∪H from mem_union.mpr (Or.inr hb)) (hea.trans heb.symm)
    subst b
    exact mem_image.mpr ⟨a,mem_inter.mpr ⟨ha,hb⟩,hea⟩

lemma cycleAllowed_map {A:∀q,Fin (cycleN q)→Finset (Fin (cycleSlots q))}
    {col:∀q,Edge (cycleN q)→Bool} {b:Bool} {n m:ℕ} {G:Graph n}
    (f:Vtx n↪Vtx m) (h:CycleAllowed A col b G) : CycleAllowed A col b (oscMap f G) := by
  obtain ⟨q,i,j,hij,hcol,hs⟩:=h
  exact ⟨q,i,j,hij,hcol,(cycleShape_map_iff f hs.1).mpr hs⟩

noncomputable def paddedCycleFamily (q m:ℕ) (hm:cycleHost q≤m) : Finset (Graph m) :=
  (cycleWitnessFamily q).image (oscMap ⟨fun v=>⟨v.val,v.isLt.trans_le hm⟩,fun a b he=>Fin.ext (congrArg (fun v : Vtx m => v.val) he)⟩)

lemma paddedCycleFamily_card (q m:ℕ) (hm:cycleHost q≤m) :
    (paddedCycleFamily q m hm).card=cycleN q := by
  classical
  unfold paddedCycleFamily
  rw [Finset.card_image_of_injOn,cycleWitnessFamily_card]
  intro G hG H hH he
  have hF:=cycleWitnessFamily_ok q
  exact (oscMap_eq_iff _ (hF.1 _ hG) (hF.1 _ hH)).mp he

lemma paddedCycleFamily_ok (q m:ℕ) (hm:cycleHost q≤m) :
    FamilyOK (OfGraphClass (evenCycleClass chosenCycleA chosenCycleCol false∪
      evenCycleClass chosenCycleA chosenCycleCol true)) (paddedCycleFamily q m hm) := by
  classical
  let f:Vtx (cycleHost q)↪Vtx m := ⟨fun v=>⟨v.val,v.isLt.trans_le hm⟩,fun a b he=>Fin.ext (congrArg (fun v : Vtx m => v.val) he)⟩
  let W:=cycleWitnessFamily q
  have hW:=cycleWitnessFamily_ok q
  change FamilyOK _ (W.image (oscMap f))
  constructor
  · intro G hG
    obtain ⟨A,hA,rfl⟩:=mem_image.mp hG
    exact oscMap_valid f (hW.1 _ hA)
  · intro G hG H hH hne
    obtain ⟨A,hA,rfl⟩:=mem_image.mp hG
    obtain ⟨B,hB,rfl⟩:=mem_image.mp hH
    have hn:A≠B:=by intro he;exact hne (congrArg _ he)
    rw [←oscMap_inter_valid f (hW.1 _ hA) (hW.1 _ hB),ofClass_union]
    have hh:=ofClass_union.mp (hW.2 _ hA _ hB hn)
    rcases hh with hh|hh
    · exact Or.inl ((ofEvenCycleClass_iff (oscMap_valid f (valid_inter (hW.1 _ hA)))).mpr
        (cycleAllowed_map f ((ofEvenCycleClass_iff (valid_inter (hW.1 _ hA))).mp hh)))
    · exact Or.inr ((ofEvenCycleClass_iff (oscMap_valid f (valid_inter (hW.1 _ hA)))).mpr
        (cycleAllowed_map f ((ofEvenCycleClass_iff (valid_inter (hW.1 _ hA))).mp hh)))

end SSGraphIntersections.UnionCounterexample
