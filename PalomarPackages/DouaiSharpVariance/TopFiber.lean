module
public import FanDelete

@[expose] public section


namespace DouaiBarycentric
open DouaiStellar DouaiStar DouaiSharp MeasureTheory Set ENNReal Finset Matrix Classical
variable {k:Nat}

theorem top_extra_two (F:Fan (L k) k) (t:↥(walls F)) {i:L k}
    (hi:i∉t.val) (hp:insert i t.val∈F.maxCones) :
    i=(wallNeighbor F t).left∨i=(wallNeighbor F t).right := by
  let N:=wallNeighbor F t
  by_cases h:i=N.left
  · exact Or.inl h
  · right
    exact (wall_other_unique F t.val N.left N.right i N.left_out N.right_out hi
      N.distinct (Ne.symm h) N.left_present N.right_present hp).symm

theorem top_fiber_filter (F:Fan (L k) k) (t:↥(walls F)) (s:↥F.maxCones) :
    s.val.filter (fun i=>delTop F s i=t)=
      if s.val=insert (wallNeighbor F t).left t.val then {(wallNeighbor F t).left}
      else if s.val=insert (wallNeighbor F t).right t.val then {(wallNeighbor F t).right}
      else ∅ := by
  let N:=wallNeighbor F t
  have hdistinct:insert N.left t.val≠insert N.right t.val := by
    intro he
    have hh:N.left∈insert N.right t.val:=he ▸ mem_insert_self _ _
    rcases mem_insert.mp hh with h|h
    · exact N.distinct h
    · exact N.left_out h
  by_cases hleft:s.val=insert N.left t.val
  · rw [ite_eq_left hleft]
    ext i
    constructor
    · intro hi
      obtain ⟨hmem,he⟩:=mem_filter.mp hi
      obtain ⟨hs,hn⟩:=(delTop_eq_iff F s t hmem).mp he
      rw [hleft] at hmem
      rcases mem_insert.mp hmem with e|e
      · exact mem_singleton.mpr e
      · exact (hn e).elim
    · intro hi
      have he:=mem_singleton.mp hi
      subst i
      have hmem:N.left∈s.val:=hleft.symm ▸ mem_insert_self _ _
      exact mem_filter.mpr ⟨hmem,(delTop_eq_iff F s t hmem).mpr ⟨hleft,N.left_out⟩⟩
  · rw [ite_eq_right hleft]
    by_cases hright:s.val=insert N.right t.val
    · rw [ite_eq_left hright]
      ext i
      constructor
      · intro hi
        obtain ⟨hmem,he⟩:=mem_filter.mp hi
        obtain ⟨hs,hn⟩:=(delTop_eq_iff F s t hmem).mp he
        rw [hright] at hmem
        rcases mem_insert.mp hmem with e|e
        · exact mem_singleton.mpr e
        · exact (hn e).elim
      · intro hi
        have he:=mem_singleton.mp hi
        subst i
        have hmem:N.right∈s.val:=hright.symm ▸ mem_insert_self _ _
        exact mem_filter.mpr ⟨hmem,(delTop_eq_iff F s t hmem).mpr ⟨hright,N.right_out⟩⟩
    · rw [ite_eq_right hright]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hmem,he⟩:=mem_filter.mp hi
      obtain ⟨hs,hn⟩:=(delTop_eq_iff F s t hmem).mp he
      have hpres:insert i t.val∈F.maxCones:=hs ▸ s.property
      rcases top_extra_two F t hn hpres with e|e
      · exact hleft (hs.trans (congrArg (fun a=>insert a t.val) e))
      · exact hright (hs.trans (congrArg (fun a=>insert a t.val) e))

/-- Exactly two slots in the top-face deletion fiber, and their
arbitrary weights are the two exterior ray weights. -/
theorem top_fiber_sum (F:Fan (L k) k) (t:↥(walls F)) {M:Type*} [AddCommMonoid M] (f:L k→M) :
    (∑ s:↥F.maxCones,∑ i∈s.val.filter (fun i=>delTop F s i=t),f i)=
      f (wallNeighbor F t).left+f (wallNeighbor F t).right := by
  let N:=wallNeighbor F t
  let sL:↥F.maxCones:=⟨insert N.left t.val,N.left_present⟩
  let sR:↥F.maxCones:=⟨insert N.right t.val,N.right_present⟩
  have hne:sL≠sR := by
    intro he
    have hh:N.left∈sR.val:=congrArg Subtype.val he ▸ (mem_insert_self _ _)
    rcases mem_insert.mp hh with h|h
    · exact N.distinct h
    · exact N.left_out h
  have he:∀ s:↥F.maxCones,∑ i∈s.val.filter (fun i=>delTop F s i=t),f i=
      (if s=sL then f N.left else 0)+(if s=sR then f N.right else 0) := by
    intro s
    rw [top_fiber_filter F t s]
    change (∑ i∈(if s.val=sL.val then {N.left} else if s.val=sR.val then {N.right} else ∅),f i)=_
    have hc:(s.val=sL.val ↔ s=sL):=Subtype.ext_iff.symm
    have hd:(s.val=sR.val ↔ s=sR):=Subtype.ext_iff.symm
    simp only [hc,hd]
    by_cases h:s=sL
    · simp [h,hne]
    · by_cases hh:s=sR
      · simp [hh,Ne.symm hne]
      · simp [h,hh]
  simp_rw [he]
  rw [sum_add_distrib]
  simp [N]

#print axioms top_fiber_sum
end DouaiBarycentric


