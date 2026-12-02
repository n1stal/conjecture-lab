module
public import MaxPeel

@[expose] public section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset
variable {D:Type*} [Fintype D] [DecidableEq D]

def bary (s:Finset (LV D)) : LV D :=
  fun i=>∑ v∈s,v i

omit [Fintype D] [DecidableEq D] in
theorem bary_rep (s:Finset (LV D)) :
    rep s (fun _=>1)=castVec (bary s) := by
  ext i
  simp [rep,castVec,bary]

omit [Fintype D] [DecidableEq D] in
theorem inCone_mono {s t:Finset (LV D)} (hst:s⊆t) {x:RV D}
    (hx:InCone s x) : InCone t x := by
  classical
  obtain ⟨c,hc⟩ := hx
  refine ⟨fun v=>if v∈s then c v else 0,⟨?_,?_⟩⟩
  · intro v hv
    dsimp
    split
    · exact hc.1 v ‹_›
    · norm_num
  · rw [rep_extend t s hst,hc.2]

omit [Fintype D] [DecidableEq D] in
theorem active_nonempty {s:Finset (LV D)} {x:RV D} (hx:InCone s x)
    (hn:x≠0) : (active s x).Nonempty := by
  by_contra h
  have he := not_nonempty_iff_eq_empty.mp h
  obtain ⟨c,hc,hcp⟩ := active_restriction s x hx
  apply hn
  rw [he] at hc
  rw [←hc.2]
  ext i
  simp [rep]

omit [Fintype D] [DecidableEq D] in
theorem active_subset_of_face {s t:Finset (LV D)} {y:RV D}
    (hf:IsFaceOf t s) (hy:InCone t y) : active s y⊆t := by
  intro v hv
  obtain ⟨hvs,c,hc,hpos⟩ := active_mem.mp hv
  exact hf.2 y hy c hc v hvs hpos

omit [Fintype D] [DecidableEq D] in
theorem active_of_positive_face {s t:Finset (LV D)} {x:RV D}
    (hf:IsFaceOf t s)
    (hcpos:∃ c,Feasible t x c ∧ ∀ v∈t,0<c v) : active s x=t := by
  classical
  obtain ⟨c,hc,hcp⟩ := hcpos
  apply Subset.antisymm (active_subset_of_face hf ⟨c,hc⟩)
  intro v hv
  let d : LV D→ℝ := fun w=>if w∈t then c w else 0
  have hd:Feasible s x d := by
    constructor
    · intro w hw
      dsimp [d]
      split
      · exact hc.1 w ‹_›
      · norm_num
    · dsimp [d]
      rw [rep_extend s t hf.1,hc.2]
  exact active_mem.mpr ⟨hf.1 hv,d,hd,by simp [d,hv,hcp v hv]⟩

omit [Fintype D] [DecidableEq D] in
theorem active_bary_face {s t:Finset (LV D)} (hf:IsFaceOf t s) :
    active s (castVec (bary t))=t := by
  apply active_of_positive_face hf
  exact ⟨fun _=>1,⟨fun _ _=>zero_le_one,bary_rep t⟩,fun _ _=>zero_lt_one⟩

/-- A nonzero point can be peeled by a strictly positive multiple
of its active-face baryray, leaving a point on a proper subface. -/
theorem maximal_peel (F:GeneralFan D) {s:Finset (LV D)} (hs:s∈F.cones)
    {x:RV D} (hx:InCone s x) (hn:x≠0) :
    ∃ (t:ℝ) (y:RV D),0<t ∧ x=t • castVec (bary (active s x))+y ∧
      InCone (active s x) y ∧ active s y ⊂ active s x := by
  classical
  let a := active s x
  have ha : a.Nonempty := active_nonempty hx hn
  obtain ⟨l,hl⟩ := F.pointed s hs
  obtain ⟨c,t,hc,ht,hct,hmax⟩ := maximum_common a x ha l
    (fun v hv=>hl v (active_subset s x hv)) (active_restriction s x hx)
  let y:RV D := x-t • castVec (bary a)
  let e:LV D→ℝ := fun v=>c v-t
  have he:Feasible a y e := by
    constructor
    · intro v hv
      dsimp [e]
      linarith [hct v hv]
    · have heq:e=(fun v=>1*c v+(-t)*1) := by ext v; dsimp [e];ring
      rw [heq,rep_linear,hc.2,bary_rep]
      ext i
      simp [y,sub_eq_add_neg]
  have hsub : active s y⊆a := active_subset_of_face (active_is_face s x hx) ⟨e,he⟩
  have hneq : active s y≠a := by
    intro hh
    have hys := inCone_mono (active_subset s x) ⟨e,he⟩
    obtain ⟨d,hd,hdp⟩ := active_restriction s y hys
    rw [hh] at hd hdp
    obtain ⟨v,hv,hmin⟩ := exists_min_image a d ha
    have hpos := hdp v hv
    let g:LV D→ℝ := fun w=>d w+t
    have hg:Feasible a x g := by
      constructor
      · intro w hw
        dsimp [g]
        linarith [hd.1 w hw]
      · have hgq:g=(fun w=>1*d w+t*1) := by ext w;dsimp [g];ring
        rw [hgq,rep_linear,hd.2,bary_rep]
        ext i
        simp [y]
    have hle := hmax g hg (t+d v) (by linarith)
      (fun w hw=>by dsimp [g];linarith [hmin w hw])
    linarith
  refine ⟨t,y,ht,?_,⟨e,he⟩,Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hneq⟩⟩
  ext i
  simp [y,a]

#print axioms maximal_peel
end DouaiBarycentric


