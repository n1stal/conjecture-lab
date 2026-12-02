module
public import Chains

@[expose] public section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset
variable {D:Type*} [Fintype D] [DecidableEq D]

theorem GeneralFan.chain_independent (F:GeneralFan D)
    {T:Finset (Finset (LV D))} {s:Finset (LV D)}
    (hs:s∈F.cones) (hT:FaceChain T s) :
    LinearIndependent ℝ (fun f:↥T=>castVec (bary f.val)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro g hg f
  let c:Finset (LV D)→ℝ := fun h=>if hh:h∈T then max 0 (g ⟨h,hh⟩) else 0
  let d:Finset (LV D)→ℝ := fun h=>if hh:h∈T then max 0 (-g ⟨h,hh⟩) else 0
  have hc:∀ h∈T,0≤c h := by intro h hh;simp [c,hh]
  have hd:∀ h∈T,0≤d h := by intro h hh;simp [d,hh]
  have he:∑ h∈T,c h • castVec (bary h)=∑ h∈T,d h • castVec (bary h) := by
    have hsum : ∑ h∈T,c h • castVec (bary h)-∑ h∈T,d h • castVec (bary h)=0 := by
      rw [←sum_sub_distrib]
      calc
        _ = ∑ h:↥T,g h • castVec (bary h.val) := by
          rw [←sum_attach]
          apply sum_congr rfl
          intro w _
          rw [←sub_smul]
          congr 1
          simp only [c,d,dite_eq_left w.property]
          rcases le_total 0 (g w) with hh|hh
          · rw [max_eq_right hh,max_eq_left (by linarith : -g w≤0)];ring
          · rw [max_eq_left hh,max_eq_right (by linarith : 0≤ -g w)];ring
        _=0 := hg
    exact sub_eq_zero.mp hsum
  have hh := F.chain_coeff_eq hs hs hT hT c d hc hd he f.val
  simp [f.property,c,d] at hh
  rcases le_total 0 (g f) with hp|hp
  · rw [max_eq_right hp,max_eq_left (by linarith : -g f≤0)] at hh
    exact hh
  · rw [max_eq_left hp,max_eq_right (by linarith : 0≤ -g f)] at hh
    linarith

omit [Fintype D] [DecidableEq D] in
theorem FlagRep.faceChain {s:Finset (LV D)} {x:RV D}
    {l:List (Finset (LV D)×ℝ)} (h:FlagRep s x l) :
    ∀ (T:Finset (Finset (LV D))), (∀ f,f∈T↔∃ t,(f,t)∈l)→FaceChain T s := by
  induction h with
  | nil =>
    intro T hT
    constructor
    · intro f hf
      obtain ⟨t,ht⟩ := (hT f).mp hf
      cases ht
    · intro f hf
      obtain ⟨t,ht⟩ := (hT f).mp hf
      cases ht
  | @cons f t y l hf hne ht hrest hnest ih =>
    intro T hT
    classical
    let U := (l.map Prod.fst).toFinset
    have hU:∀ g,g∈U↔∃ a,(g,a)∈l := by
      intro g
      simp [U,List.mem_map]
    have hc := ih U hU
    have hTe:T=insert f U := by
      ext g
      rw [hT,mem_insert,hU]
      constructor
      · rintro ⟨a,ha⟩
        rcases List.mem_cons.mp ha with he|he
        · exact Or.inl (congrArg Prod.fst he)
        · exact Or.inr ⟨a,he⟩
      · rintro (rfl|⟨a,ha⟩)
        · exact ⟨t,by simp⟩
        · exact ⟨a,by simp [ha]⟩
    rw [hTe]
    constructor
    · intro g hg
      rcases mem_insert.mp hg with rfl|hg
      · exact ⟨hf,hne⟩
      · exact hc.1 g hg
    · intro g hg j hj
      rcases mem_insert.mp hg with rfl|hg
      · rcases mem_insert.mp hj with rfl|hj
        · exact Or.inl (Subset.refl _)
        · obtain ⟨a,ha⟩ := (hU j).mp hj
          exact Or.inr (hnest (j,a) ha).1
      · rcases mem_insert.mp hj with he|hj
        · rw [he]
          obtain ⟨a,ha⟩ := (hU g).mp hg
          exact Or.inl (hnest (g,a) ha).1
        · exact hc.2 g hg j hj

#print axioms GeneralFan.chain_independent
end DouaiBarycentric


