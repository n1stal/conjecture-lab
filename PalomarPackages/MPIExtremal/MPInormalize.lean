module
public import MPIlowerCount
@[expose] public section
namespace MPI
set_option linter.unusedSectionVars false
section
variable {V:Type*} [PartialOrder V] [DecidableEq V] [DecidableRel ((·≤·):V→V→Prop)]

lemma pred_split (v:V) (s:List V) (h:∃ a∈s,a≤v) :
    ∃ mid a tail, s=mid++a::tail ∧ a≤v ∧ ∀ b∈mid,¬b≤v := by
  induction s with
  | nil=>simp at h
  | cons b s ih=>
    by_cases hb:b≤v
    · exact ⟨[],b,s,rfl,hb,by simp⟩
    · obtain ⟨mid,a,tail,he,ha,hm⟩:=ih (by
        obtain ⟨a,ha,hav⟩:=h
        rcases List.mem_cons.mp ha with rfl|ha
        · contradiction
        · exact ⟨a,ha,hav⟩)
      refine ⟨b::mid,a,tail,by simp [he],ha,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact hb
      · exact hm z hz

lemma relaxed_nonv {v x y:V} (hx:x≠v) (hy:y≠v) (h:relaxed v x y) :
    ¬y≤x := by
  rcases h with h|h|h
  · contradiction
  · contradiction
  · exact h

lemma relaxed_right_swap (v a:V) (p mid s:List V)
    (_hN:(p++v::(mid++a::s)).Nodup)
    (hR:(p++v::(mid++a::s)).Pairwise (relaxed v))
    (ha:a≤v) (hm:∀ z∈mid,¬ z≤v) :
    (p++a::(mid++v::s)).Pairwise (relaxed v) := by
  have h1:=List.pairwise_append.mp hR
  have h2:=List.pairwise_cons.mp h1.2.1
  have h3:=List.pairwise_append.mp h2.2
  have h4:=List.pairwise_cons.mp h3.2.1
  apply List.pairwise_append.mpr
  refine ⟨h1.1,?_,?_⟩
  · apply List.pairwise_cons.mpr
    refine ⟨?_,?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with h|h
      · exact Or.inr (Or.inr (fun he=>hm x h (he.trans ha)))
      · rcases List.mem_cons.mp h with rfl|hx
        · exact Or.inr (Or.inl rfl)
        · exact h4.1 x hx
    · apply List.pairwise_append.mpr
      refine ⟨h3.1,List.pairwise_cons.mpr ⟨fun _ _=>Or.inl rfl,h4.2⟩,?_⟩
      intro x hx y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact Or.inr (Or.inl rfl)
      · exact h3.2.2 x hx y (List.mem_cons_of_mem _ hy)
  · intro x hx y hy
    apply h1.2.2 x hx y
    simp only [List.mem_cons,List.mem_append] at hy ⊢
    tauto

lemma swap_perm (v a:V) (p mid s:List V) :
    (p++a::(mid++v::s)).Perm (p++v::(mid++a::s)) := by
  apply List.Perm.append_left
  calc
    (a::(mid++v::s)).Perm (a::v::(mid++s)) := List.Perm.cons _ (List.perm_middle)
    (a::v::(mid++s)).Perm (v::a::(mid++s)) := List.Perm.swap _ _ _
    (v::a::(mid++s)).Perm (v::(mid++a::s)) := List.Perm.cons _ (List.perm_middle.symm)

lemma swap_marks (v a:V) (p mid s:List V) (hav:a≠v)
    (hac:isComp v a) (hm:∀ z∈mid,¬isComp v z) :
    (p++a::(mid++v::s)).map (compMark v)=(p++v::(mid++a::s)).map (compMark v) ∧
    (p++a::(mid++v::s)).filter (unrelatedMark v)=(p++v::(mid++a::s)).filter (unrelatedMark v) ∧
    (p++a::(mid++v::s)).filter (restMark v)=(p++v::(mid++a::s)).filter (restMark v) := by
  have h1:compMark v a=true:=by simp [compMark,hac]
  have h2:compMark v v=true:=by simp [compMark,isComp]
  have h3:unrelatedMark v a=false:=by simp [unrelatedMark_eq_not,h1]
  have h4:unrelatedMark v v=false:=by simp [unrelatedMark_eq_not,h2]
  have h5:restMark v a=true:=by simp [restMark,hac,hav]
  have h6:restMark v v=false:=by simp [restMark]
  have he:mid.filter (restMark v)=[]:=by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    simp [restMark,hm x hx]
  simp [List.map_append,List.filter_append,h1,h2,h3,h4,h5,h6,he]

lemma normalize_right (v:V) (p s:List V)
    (hN:(p++v::s).Nodup) (hR:(p++v::s).Pairwise (relaxed v))
    (hpre:∀ a∈p,¬v≤a) :
    ∃ L:List V, L.Nodup ∧ L.toFinset=(p++v::s).toFinset ∧ L.Pairwise (fun x y=>¬ y≤x) ∧
      L.map (compMark v)=(p++v::s).map (compMark v) ∧
      L.filter (unrelatedMark v)=(p++v::s).filter (unrelatedMark v) ∧
      L.filter (restMark v)=(p++v::s).filter (restMark v) := by
  by_cases hbad:∃ a∈s,a≤v
  · obtain ⟨mid,a,tail,hst,ha,hmid⟩:=pred_split v s hbad
    subst s
    have hav:a≠v:=by
      intro h
      subst a
      simp [List.nodup_append] at hN
    have hpairMid:(mid++a::tail).Pairwise (relaxed v):=by
      have hh:=(List.pairwise_append.mp hR).2.1
      exact (List.pairwise_cons.mp hh).2
    have hmc:∀ z∈mid,¬isComp v z:=by
      intro z hz h
      rcases h with h|h
      · exact hmid z hz h
      · have hzv:z≠v:=by intro he; subst z; exact hmid v hz le_rfl
        have hr:relaxed v z a:=(List.pairwise_append.mp hpairMid).2.2 z hz a (by simp)
        exact relaxed_nonv hzv hav hr (ha.trans h)
    have hpw:=relaxed_right_swap v a p mid tail (by simpa using hN) (by simpa using hR) ha hmid
    have hp:=swap_perm v a p mid tail
    have hn:=hp.nodup_iff.mpr (by simpa using hN)
    have hpre' : ∀ x∈p++a::mid,¬v≤x:=by
      intro x hx
      simp only [List.mem_append,List.mem_cons] at hx
      rcases hx with h|rfl|h
      · exact hpre x h
      · exact fun hva=>hav (le_antisymm ha hva)
      · exact fun hvx=>hmc x h (Or.inr hvx)
    obtain ⟨L,hLn,hLs,hLp,hLm,hLd,hLc⟩:=normalize_right v (p++a::mid) tail
      (by simpa [List.append_assoc] using hn) (by simpa [List.append_assoc] using hpw) hpre'
    have hSwap:=swap_marks v a p mid tail hav (Or.inl ha) hmc
    refine ⟨L,hLn,?_,hLp,?_,?_,?_⟩
    · calc
        L.toFinset=(p++a::(mid++v::tail)).toFinset:=by simpa [List.append_assoc] using hLs
        _=(p++v::(mid++a::tail)).toFinset:=List.toFinset_eq_of_perm _ _ hp
    · exact (by simpa [List.append_assoc] using hLm : L.map (compMark v)=(p++a::(mid++v::tail)).map (compMark v)).trans hSwap.1
    · exact (by simpa [List.append_assoc] using hLd : L.filter (unrelatedMark v)=(p++a::(mid++v::tail)).filter (unrelatedMark v)).trans hSwap.2.1
    · exact (by simpa [List.append_assoc] using hLc : L.filter (restMark v)=(p++a::(mid++v::tail)).filter (restMark v)).trans hSwap.2.2
  · have hpost:∀ a∈s,¬a≤v:=by
      intro a ha he
      exact hbad ⟨a,ha,he⟩
    have hpv: v∉p:=by
      intro hv
      exact hpre v hv le_rfl
    have hsv: v∉s:=by
      intro hv
      exact hpost v hv le_rfl
    refine ⟨p++v::s,hN,rfl,?_,rfl,rfl,rfl⟩
    rw [List.pairwise_append,List.pairwise_cons] at hR ⊢
    refine ⟨hR.1.imp_of_mem ?_,⟨hpost,hR.2.1.2.imp_of_mem ?_⟩,?_⟩
    · intro a b ha hb h
      exact relaxed_nonv (v:=v) (fun h=>hpv (by simpa [←h] using ha)) (fun h=>hpv (by simpa [←h] using hb)) h
    · intro a b ha hb h
      exact relaxed_nonv (v:=v) (fun h=>hsv (by simpa [←h] using ha)) (fun h=>hsv (by simpa [←h] using hb)) h
    · intro a ha b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact hpre a ha
      · exact relaxed_nonv (v:=v) (fun h=>hpv (by simpa [←h] using ha)) (fun h=>hsv (by simpa [←h] using hb))
          (hR.2.2 a ha b (List.mem_cons_of_mem _ hb))
termination_by s.length
decreasing_by rw [hst,List.length_append,List.length_cons]; omega

theorem normalize_exists : NormalizeExists (V:=V) := by
  intro v l hN hv hR
  have hsplit (a:V) (l:List V) (h:a∈l) : ∃ p s,l=p++a::s:=by
    induction l with
    | nil=>simp at h
    | cons x xs ih=>
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨[],xs,rfl⟩
      · obtain ⟨p,s,he⟩:=ih h
        exact ⟨x::p,s,by simp [he]⟩
  obtain ⟨p,s,he⟩:=hsplit v l hv
  subst l
  by_cases hpre:∀ a∈p,¬v≤a
  · exact normalize_right v p s hN hR hpre
  · have hpost:∀ a∈s,¬a≤v:=by
      intro a ha hva
      have hex:∃ b∈p,v≤b:=by
        push Not at hpre
        exact hpre
      obtain ⟨b,hb,hvb⟩:=hex
      have hnn:=List.nodup_append.mp hN
      have hpv:v∉p:=fun hvp=>hnn.2.2 v hvp v List.mem_cons_self rfl
      have hsv:v∉s:=(List.nodup_cons.mp hnn.2.1).1
      have hab:relaxed v b a:=(List.pairwise_append.mp hR).2.2 b hb a (List.mem_cons_of_mem _ ha)
      exact relaxed_nonv (v:=v) (fun h=>hpv (h ▸ hb)) (fun h=>hsv (h ▸ ha)) hab (hva.trans hvb)
    have hre:(p++v::s).reverse=s.reverse++v::p.reverse:=by simp [List.reverse_append,List.append_assoc]
    let vD:Vᵒᵈ:=v
    let pD:List Vᵒᵈ:=s.reverse
    let sD:List Vᵒᵈ:=p.reverse
    have hnD:(pD++vD::sD).Nodup:=by
      change (s.reverse++v::p.reverse).Nodup
      rw [←hre,List.nodup_reverse]
      exact hN
    have hrD:(pD++vD::sD).Pairwise (relaxed vD):=by
      change (s.reverse++v::p.reverse).Pairwise (fun x y=>x=v∨y=v∨¬x≤y)
      rw [←hre,List.pairwise_reverse]
      exact hR.imp (fun h=>by rcases h with h|h|h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h))
    have hpD:∀ a∈pD,¬vD≤a:=by
      intro a ha
      let a0:V:=a
      change ¬a0≤v
      exact hpost a0 (List.mem_reverse.mp ha)
    obtain ⟨L,hLn,hLs,hLp,hLm,hLd,hLc⟩:=normalize_right vD pD sD hnD hrD hpD
    have hCM : (compMark vD : Vᵒᵈ→Bool)=compMark v := by
      funext a
      let a0:V:=a
      have he:isComp vD a↔isComp v a0:=by
        change (v≤a0 ∨ a0≤v) ↔ (a0≤v ∨ v≤a0)
        exact or_comm
      unfold compMark
      by_cases h:isComp vD a
      · simp [h]
        exact he.mp h
      · simp [h]
        exact (not_congr he).mp h
    have hUM : (unrelatedMark vD : Vᵒᵈ→Bool)=unrelatedMark v := by
      funext a
      let a0:V:=a
      calc
        unrelatedMark vD a = !(compMark vD a):=unrelatedMark_eq_not _ _
        _= !(compMark v a0):=congrArg (fun f=> !(f a)) hCM
        _=unrelatedMark v a0:=(unrelatedMark_eq_not _ _).symm
    have hRM : (restMark vD : Vᵒᵈ→Bool)=restMark v := by
      funext a
      let a0:V:=a
      have he:(isComp vD a ∧ a≠vD)↔ (isComp v a0 ∧ a0≠v):=by
        change ((v≤a0 ∨ a0≤v)∧a0≠v) ↔ ((a0≤v ∨ v≤a0)∧a0≠v)
        tauto
      unfold restMark
      by_cases h:isComp vD a ∧ a≠vD
      · simp [h]
        exact he.mp h
      · simp [h]
        intro hc
        by_contra hn
        exact h (he.mpr ⟨hc,hn⟩)
    let L0:List V:=L
    have hN0:L0.Nodup:=hLn
    have hS0:L0.toFinset=(s.reverse++v::p.reverse).toFinset:=hLs
    have hP0:L0.Pairwise (fun x y:V=>¬x≤y):=hLp
    have hM0:L0.map (compMark v)=(s.reverse++v::p.reverse).map (compMark v):=by
      rw [hCM] at hLm
      exact hLm
    have hD0:L0.filter (unrelatedMark v)=(s.reverse++v::p.reverse).filter (unrelatedMark v):=by
      rw [hUM] at hLd
      exact hLd
    have hC0:L0.filter (restMark v)=(s.reverse++v::p.reverse).filter (restMark v):=by
      rw [hRM] at hLc
      exact hLc
    refine ⟨L0.reverse,List.nodup_reverse.mpr hN0,?_,?_,?_,?_,?_⟩
    · rw [List.toFinset_reverse,hS0,←hre,List.toFinset_reverse]
    · rw [List.pairwise_reverse]
      exact hP0
    · rw [List.map_reverse,hM0,←hre,List.map_reverse,List.reverse_reverse]
    · rw [List.filter_reverse,hD0,←hre,List.filter_reverse,List.reverse_reverse]
    · rw [List.filter_reverse,hC0,←hre,List.filter_reverse,List.reverse_reverse]

#print axioms normalize_exists

end
end MPI
