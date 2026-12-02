module
public import BodyVolume

@[expose] public section


namespace DouaiBarycentric
open DouaiStellar DouaiStar DouaiSharp MeasureTheory Set ENNReal Finset Matrix Classical
variable {k:Nat}

noncomputable def ridges (F:Fan (L k) k) : Finset (Finset (L k)) :=
  (F.maxCones.biUnion (fun s=>s.powerset)).filter (fun w=>w.card=k)

theorem mem_ridges (F:Fan (L k) k) (r:Finset (L k)) :
    r∈ridges F↔r.card=k∧∃ s∈F.maxCones,r⊆s := by
  unfold ridges
  simp [and_comm]

theorem erase_mem_walls (F:Fan (L k) k) (s:↥F.maxCones) {i:L k} (hi:i∈s.val) :
    s.val.erase i∈walls F := by
  apply (mem_walls F _).mpr
  refine ⟨?_,s.val,s.property,erase_subset _ _⟩
  rw [card_erase_of_mem hi,F.card _ s.property]
  omega

theorem erase_mem_ridges (F:Fan (L k) k) (t:↥(walls F)) {i:L k} (hi:i∈t.val) :
    t.val.erase i∈ridges F := by
  obtain ⟨hc,s,hs,hsub⟩:=(mem_walls F t.val).mp t.property
  apply (mem_ridges F _).mpr
  refine ⟨?_,s,hs,Finset.Subset.trans (erase_subset _ _) hsub⟩
  rw [card_erase_of_mem hi,hc]
  omega

theorem walls_nonempty (F:Fan (L k) k) : (walls F).Nonempty := by
  obtain ⟨s,hs,c,hc,he⟩:=F.complete (0:RV (Dim k))
  have hnon:s.Nonempty:=card_pos.mp (by rw [F.card s hs];omega)
  obtain ⟨i,hi⟩:=hnon
  exact ⟨s.erase i,erase_mem_walls F ⟨s,hs⟩ hi⟩

theorem ridges_nonempty (F:Fan (L k) k) : (ridges F).Nonempty := by
  obtain ⟨w,hw⟩:=walls_nonempty F
  have hnon:w.Nonempty:=card_pos.mp (by rw [((mem_walls F w).mp hw).1];omega)
  obtain ⟨i,hi⟩:=hnon
  exact ⟨w.erase i,erase_mem_ridges F ⟨w,hw⟩ hi⟩

noncomputable def delTop (F:Fan (L k) k) (s:↥F.maxCones) (i:L k) : ↥(walls F) :=
  if hi:i∈s.val then ⟨s.val.erase i,erase_mem_walls F s hi⟩
  else ⟨(walls_nonempty F).choose,(walls_nonempty F).choose_spec⟩

noncomputable def delWall (F:Fan (L k) k) (t:↥(walls F)) (i:L k) : ↥(ridges F) :=
  if hi:i∈t.val then ⟨t.val.erase i,erase_mem_ridges F t hi⟩
  else ⟨(ridges_nonempty F).choose,(ridges_nonempty F).choose_spec⟩

theorem delTop_spec (F:Fan (L k) k) (s:↥F.maxCones) {i:L k} (hi:i∈s.val) :
    (delTop F s i).val=s.val.erase i := by unfold delTop;rw [dite_eq_left hi]

theorem delWall_spec (F:Fan (L k) k) (s:↥(walls F)) {i:L k} (hi:i∈s.val) :
    (delWall F s i).val=s.val.erase i := by unfold delWall;rw [dite_eq_left hi]

theorem delTop_eq_iff (F:Fan (L k) k) (s:↥F.maxCones) (t:↥(walls F)) {i:L k}
    (hi:i∈s.val) : delTop F s i=t↔s.val=insert i t.val∧i∉t.val := by
  rw [Subtype.ext_iff,delTop_spec F s hi]
  constructor
  · intro h
    have ht:i∉t.val := by rw [←h];exact notMem_erase _ _
    exact ⟨by rw [←h,insert_erase hi],ht⟩
  · rintro ⟨he,hnot⟩
    rw [he,erase_insert hnot]

theorem delWall_eq_iff (F:Fan (L k) k) (s:↥(walls F)) (t:↥(ridges F)) {i:L k}
    (hi:i∈s.val) : delWall F s i=t↔s.val=insert i t.val∧i∉t.val := by
  rw [Subtype.ext_iff,delWall_spec F s hi]
  constructor
  · intro h
    have ht:i∉t.val := by rw [←h];exact notMem_erase _ _
    exact ⟨by rw [←h,insert_erase hi],ht⟩
  · rintro ⟨he,hnot⟩
    rw [he,erase_insert hnot]

#print axioms delTop_spec
#print axioms delWall_spec
end DouaiBarycentric


