module
public import Peel

@[expose] public section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset
variable {D:Type*} 

/-- Descending flags of nonempty faces with strictly positive barycentric
weights. The recursive representation encodes strict face inclusion. -/
inductive FlagRep (s:Finset (LV D)) : RV D→List (Finset (LV D)×ℝ)→Prop
| nil : FlagRep s 0 []
| cons {f:Finset (LV D)} {t:ℝ} {y:RV D} {l:List (Finset (LV D)×ℝ)}
    (hf:IsFaceOf f s) (hne:f.Nonempty) (ht:0<t)
    (rest:FlagRep s y l) (nest:∀ p∈l,p.1⊂f) :
    FlagRep s (t • castVec (bary f)+y) ((f,t)::l)

theorem bary_add_pos {f:Finset (LV D)} {t:ℝ} (ht:0<t)
    {y:RV D} (hy:InCone f y) :
    ∃ c,Feasible f (t • castVec (bary f)+y) c ∧ ∀ v∈f,0<c v := by
  obtain ⟨d,hd⟩ := hy
  let c : LV D→ℝ := fun v=>t*1+1*d v
  have hp : ∀ v∈f,0<c v := by intro v hv;dsimp [c];linarith [hd.1 v hv]
  refine ⟨c,⟨fun v hv=>(hp v hv).le,?_⟩,hp⟩
  dsimp [c]
  rw [rep_linear,bary_rep,hd.2,one_smul]

theorem FlagRep.inCone_super {s:Finset (LV D)} {x:RV D} {l:List (Finset (LV D)×ℝ)}
    (h:FlagRep s x l) (f:Finset (LV D)) (hsub:∀ p∈l,p.1⊆f) : InCone f x := by
  induction h generalizing f with
  | nil =>
    refine ⟨fun _=>0,⟨fun _ _=>le_rfl,?_⟩⟩
    ext i
    simp [rep]
  | @cons g t y l hg hne ht hrest hnest ih =>
    have hy : InCone g y := ih g (fun p hp=>(hnest p hp).1)
    obtain ⟨c,hc,_⟩ := bary_add_pos ht hy
    exact inCone_mono (hsub (g,t) (by simp)) ⟨c,hc⟩

theorem FlagRep.inCone {s:Finset (LV D)} {x:RV D} {l:List (Finset (LV D)×ℝ)}
    (h:FlagRep s x l) : InCone s x := by
  cases h with
  | nil =>
    exact FlagRep.inCone_super (s:=s) FlagRep.nil s (by simp)
  | @cons f t y l hf hne ht hrest hnest =>
    exact (FlagRep.cons hf hne ht hrest hnest).inCone_super s (by
      intro p hp
      rcases List.mem_cons.mp hp with he|he
      · subst p;exact hf.1
      · exact Subset.trans (hnest p he).1 hf.1)

theorem FlagRep.active_cons {s f:Finset (LV D)} {x:RV D}
    {t:ℝ} {l:List (Finset (LV D)×ℝ)}
    (h:FlagRep s x ((f,t)::l)) : active s x=f := by
  cases h with
  | cons hf hne ht hrest hnest =>
    have hy := hrest.inCone_super f (fun p hp=>(hnest p hp).1)
    exact active_of_positive_face hf (bary_add_pos ht hy)

variable [Fintype D]

theorem FlagRep.active_nil {s:Finset (LV D)}
    (l:RV D) (hl:∀ v∈s,0<scalar l (castVec v)) :
    active s 0=∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨hvs,c,hc,hp⟩ := active_mem.mp hv
  have he : scalar l (rep s c)=scalar l (0:RV D) := congrArg (scalar l) hc.2
  have hzero : scalar l (0:RV D)=0 := by simp [scalar]
  rw [hzero,scalar_rep] at he
  have hle : c v * scalar l (castVec v) ≤ ∑ w∈s,c w * scalar l (castVec w) :=
    single_le_sum (fun w hw=>mul_nonneg (hc.1 w hw) (hl w hw).le) hvs
  rw [he] at hle
  exact (not_le_of_gt (mul_pos hp (hl v hvs))) hle

theorem FlagRep.active_bound {s f:Finset (LV D)} {y:RV D}
    {l:List (Finset (LV D)×ℝ)}
    (h:FlagRep s y l) (hne:f.Nonempty)
    (ll:RV D) (hl:∀ v∈s,0<scalar ll (castVec v))
    (hnest:∀ p∈l,p.1⊂f) : active s y⊂f := by
  cases h with
  | nil =>
    rw [FlagRep.active_nil ll hl]
    exact empty_ssubset.mpr hne
  | @cons g t z l hg hgn ht hrest hng =>
    rw [FlagRep.active_cons (FlagRep.cons hg hgn ht hrest hng)]
    exact hnest (g,t) (by simp)
  
variable [DecidableEq D]

theorem GeneralFan.flag_exists (F:GeneralFan D) {s:Finset (LV D)} (hs:s∈F.cones)
    (x:RV D) (hx:InCone s x) :
    ∃ l,FlagRep s x l ∧ ∀ p∈l,p.1⊆active s x := by
  classical
  by_cases hn:x=0
  · subst x
    exact ⟨[],FlagRep.nil,by simp⟩
  obtain ⟨t,y,ht,heq,hy,hsub⟩ := maximal_peel F hs hx hn
  have hys : InCone s y := inCone_mono (active_subset s x) hy
  obtain ⟨l,hl,hbound⟩ := GeneralFan.flag_exists F hs y hys
  have hnest : ∀ p∈l,p.1⊂active s x := fun p hp=>Finset.ssubset_of_subset_of_ssubset (hbound p hp) hsub
  refine ⟨(active s x,t)::l,?_,?_⟩
  · have h := FlagRep.cons (active_is_face s x hx) (active_nonempty hx hn) ht hl hnest
    exact Eq.mp (congrArg (fun u=>FlagRep s u ((active s x,t)::l)) heq.symm) h
  · intro p hp
    rcases List.mem_cons.mp hp with h|h
    · subst p;exact Subset.refl _
    · exact (hnest p h).1
termination_by (active s x).card
decreasing_by exact card_lt_card hsub

#print axioms GeneralFan.flag_exists
end DouaiBarycentric


