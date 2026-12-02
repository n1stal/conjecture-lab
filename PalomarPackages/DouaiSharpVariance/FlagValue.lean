module
public import Unique

@[expose] public section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset
variable {D:Type*}

def flagValue (l:List (Finset (LV D)×ℝ)) : RV D :=
  (l.map fun p=>p.2 • castVec (bary p.1)).sum

theorem flagValue_cons (f:Finset (LV D)) (t:ℝ) (l:List (Finset (LV D)×ℝ)) :
    flagValue ((f,t)::l)=t • castVec (bary f)+flagValue l := by
  simp [flagValue]

theorem FlagRep.of_list {s:Finset (LV D)} (l:List (Finset (LV D)×ℝ))
    (hface:∀ p∈l,IsFaceOf p.1 s ∧ p.1.Nonempty ∧ 0<p.2)
    (hnest:l.Pairwise (fun p q=>q.1⊂p.1)) : FlagRep s (flagValue l) l := by
  induction l with
  | nil => exact FlagRep.nil
  | cons p l ih =>
    obtain ⟨f,t⟩ := p
    obtain ⟨hf,hn,ht⟩ := hface (f,t) (by simp)
    have htail := List.pairwise_cons.mp hnest
    rw [flagValue_cons]
    exact FlagRep.cons hf hn ht (ih (fun p hp=>hface p (by simp [hp])) htail.2) htail.1

/-- Removing zero-weight entries does not alter the represented vector. -/
noncomputable def positiveFlag (l:List (Finset (LV D)×ℝ)) :
    List (Finset (LV D)×ℝ) :=
  l.filter fun p=>0<p.2

theorem positiveFlag_value (l:List (Finset (LV D)×ℝ))
    (hn:∀ p∈l,0≤p.2) : flagValue (positiveFlag l)=flagValue l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨f,t⟩ := p
    have ht := hn (f,t) (by simp)
    have hit := ih (fun p hp=>hn p (by simp [hp]))
    by_cases hpos:0<t
    · rw [show positiveFlag ((f,t)::l)=(f,t)::positiveFlag l by simp [positiveFlag,hpos]]
      rw [flagValue_cons,flagValue_cons,hit]
    · have he:t=0 := by linarith
      rw [show positiveFlag ((f,t)::l)=positiveFlag l by simp [positiveFlag,hpos]]
      rw [hit,flagValue_cons,he,zero_smul,zero_add]

theorem positiveFlag_valid {s:Finset (LV D)} (l:List (Finset (LV D)×ℝ))
    (hface:∀ p∈l,IsFaceOf p.1 s ∧ p.1.Nonempty)
    (hnest:l.Pairwise (fun p q=>q.1⊂p.1)) :
    FlagRep s (flagValue (positiveFlag l)) (positiveFlag l) := by
  apply FlagRep.of_list
  · intro p hp
    have hh := List.mem_filter.mp hp
    exact ⟨(hface p hh.1).1,(hface p hh.1).2,of_decide_eq_true hh.2⟩
  · exact hnest.sublist (List.filter_sublist)

variable [Fintype D] [DecidableEq D]

/-- A geometric baryray determines its entire original face. -/
theorem GeneralFan.bary_inj (F:GeneralFan D) {s z f g:Finset (LV D)}
    (hs:s∈F.cones) (hz:z∈F.cones)
    (hf:IsFaceOf f s) (hg:IsFaceOf g z)
    (he:bary f=bary g) : f=g := by
  have hx:InCone f (castVec (bary f)) := ⟨fun _=>1,fun _ _=>zero_le_one,bary_rep f⟩
  have hy:InCone g (castVec (bary g)) := ⟨fun _=>1,fun _ _=>zero_le_one,bary_rep g⟩
  have hh := F.active_eq hs hz (inCone_mono hf.1 hx) (inCone_mono hg.1 (he.symm ▸ hy))
  rw [active_bary_face hf,he,active_bary_face hg] at hh
  exact hh

/-- The positive parts of any nonnegative descending flag expressions
of the same point agree, even when zero weights are included. -/
theorem GeneralFan.positiveFlag_unique (F:GeneralFan D)
    {s z:Finset (LV D)} (hs:s∈F.cones) (hz:z∈F.cones)
    (l m:List (Finset (LV D)×ℝ))
    (hl:∀ p∈l,IsFaceOf p.1 s ∧ p.1.Nonempty ∧ 0≤p.2)
    (hm:∀ p∈m,IsFaceOf p.1 z ∧ p.1.Nonempty ∧ 0≤p.2)
    (hln:l.Pairwise (fun p q=>q.1⊂p.1)) (hmn:m.Pairwise (fun p q=>q.1⊂p.1))
    (he:flagValue l=flagValue m) :
    positiveFlag l=positiveFlag m := by
  apply F.flag_unique hs hz (positiveFlag_valid l (fun p hp=>⟨(hl p hp).1,(hl p hp).2.1⟩) hln)
    (positiveFlag_valid m (fun p hp=>⟨(hm p hp).1,(hm p hp).2.1⟩) hmn)
  rwa [positiveFlag_value l (fun p hp=>(hl p hp).2.2),positiveFlag_value m (fun p hp=>(hm p hp).2.2)]

#print axioms GeneralFan.bary_inj
#print axioms GeneralFan.positiveFlag_unique
end DouaiBarycentric


