module
public import LERMove
@[expose] public section
open Finset
namespace LER
set_option linter.unusedSectionVars false
section
variable {V:Type*} [PartialOrder V] [DecidableEq V] [DecidableRel ((·≤·):V→V→Prop)]
lemma restore_original {l:List V} {y:V} (hy:y∈l) :
    (l.erase y).insertIdx (l.idxOf y) y=l := by
  rw [List.erase_eq_eraseIdx_of_idxOf (rfl : l.idxOf y=l.idxOf y)]
  simpa only [List.getElem_idxOf] using
    List.insertIdx_eraseIdx_getElem (List.idxOf_lt_length_of_mem hy)
lemma extension_of_perm {S:Finset V} {l q:List V} (hl:l∈extensions S)
    (hp:q.Perm l) (hq:q.Pairwise (fun x y=>¬y≤x)) : q∈extensions S := by
  refine (mem_extensions _ _).mpr ⟨hp.nodup_iff.mpr (ext_nodup hl),?_,hq⟩
  rw [List.toFinset_eq_of_perm _ _ hp,(mem_extensions _ _).mp hl |>.2.1]
lemma erase_moved {a b c:List V} {y:V} (hl:(a++(y::(b++c))).Nodup) :
    (a++(y::(b++c))).erase y=(a++b++y::c).erase y := by
  have hn: y∉a:=by
    intro h
    exact (List.nodup_append.mp hl).2.2 _ h _ (by simp) rfl
  have hm:y∉b:=by
    intro h
    exact (List.nodup_cons.mp (List.nodup_append.mp hl).2.1).1 (List.mem_append_left c h)
  rw [List.erase_append_right _ hn,List.erase_cons_head,
    List.erase_append_right _ (by simp [hn,hm]),List.erase_cons_head,List.append_assoc]
lemma extension_len {S:Finset V} {l:List V} (h:l∈extensions S) :
    l.length=S.card := by
  rw [←List.toFinset_card_of_nodup (ext_nodup h),(mem_extensions _ _).mp h |>.2.1]
def restore (v:V) (q:List V) (j:ℕ) : List V :=
  match gapHead v q with
  | none => q
  | some y => (q.erase y).insertIdx j y
noncomputable def goodExtensions (v:V) (S:Finset V) : Finset (List V) :=
  (extensions S).filter (good v)
lemma normalize {S:Finset V} {v:V} (hv:v∉S)
    (hY:∃ y∈S,incomp v y) {l:List V} (hl:l∈extensions S) :
    ∃ q∈goodExtensions v S, ∃ j<S.card, restore v q j=l := by
  classical
  let A:=cut v l
  let B:=suffix v l
  have hs:A++B=l:=split_cut v l
  have ha:∀ h:A≠[], A.getLast h<v:=cut_last_lower v l
  have hB:∀ u∈B,¬u<v:=fun u hu=>suffix_nonlower v l hu
  have hA:∀ u∈A,¬v<u:=fun u hu=>cut_no_upper (ext_pairwise hl) hu
  have hne:∀ u∈l,u≠v:=by
    intro u hu he
    exact hv (he ▸ (ext_mem hl).mp hu)
  by_cases hg:good v l
  · obtain ⟨y,hy,hyc⟩:=hg
    have hm:y∈l:=mem_suffix (List.mem_of_head? hy)
    refine ⟨l,mem_filter.mpr ⟨hl,⟨y,hy,hyc⟩⟩,l.idxOf y,?_,?_⟩
    · rw [←extension_len hl]; exact List.idxOf_lt_length_of_mem hm
    · simp [restore,hy,restore_original hm]
  · by_cases hleft:∃ y∈A,incomp v y
    · obtain ⟨a,y,b,he,hy,hb⟩:=split_last hleft
      have hbL:∀ u∈b,u<v:=by
        intro u hu
        have hum:u∈A:=by rw [he]; simp [hu]
        by_contra hh
        exact hb u hu (incomp_of_not_lt (hA u hum) hh (hne u (mem_cut hum)))
      have hbne:b≠[]:=by
        intro h
        subst b
        have hAne:A≠[]:=by rw [he]; simp
        have hk:=ha hAne
        have hopt:A.getLast?=some y:=by rw [he];simp
        have hyl:A.getLast hAne=y:=List.getLast_of_getLast?_eq_some hopt
        rw [hyl] at hk
        exact hy.2 hk.le
      let q:=a++b++y::B
      have hL:l=a++(y::(b++B)):=by rw [←hs,he]; simp [List.append_assoc]
      have hqm:q.Perm l:=by rw [hL]; exact (move_perm a b B y).symm
      have hp:l.Pairwise (fun x y=>¬y≤x):=ext_pairwise hl
      rw [hL] at hp
      have hq: q∈extensions S:=extension_of_perm hl hqm
        (pairwise_move_right hp (fun u hu=>not_y_le_lower hy (hbL u hu)))
      have hqh:gapHead v q=some y:=by
        apply gap_head_of_split
        · intro h
          rw [List.getLast_append_right hbne]
          exact hbL _ (List.getLast_mem hbne)
        · intro u hu
          rcases List.mem_cons.mp hu with rfl|hu
          · exact fun h=>hy.2 h.le
          · exact hB u hu
      have hm:y∈l:=by rw [hL];simp
      have her:l.erase y=q.erase y:=by
        have hnod:=ext_nodup hl
        rw [hL] at hnod
        change l.erase y=(a++b++y::B).erase y
        rw [hL]
        exact erase_moved hnod
      refine ⟨q,mem_filter.mpr ⟨hq,⟨y,hqh,hy⟩⟩,l.idxOf y,?_,?_⟩
      · rw [←extension_len hl]; exact List.idxOf_lt_length_of_mem hm
      · simp [restore,hqh,←her,restore_original hm]
    · have hright:∃ y∈B,incomp v y:=by
        obtain ⟨y,hy,hyc⟩:=hY
        have hmem:(y∈A++B):=by rw [hs]; exact (ext_mem hl).mpr hy
        rcases List.mem_append.mp hmem with hmem|hmem
        · exact False.elim (hleft ⟨y,hmem,hyc⟩)
        · exact ⟨y,hmem,hyc⟩
      obtain ⟨b,y,c,he,hy,hb⟩:=split_first hright
      have hbU:∀ u∈b,v<u:=by
        intro u hu
        have hum:u∈B:=by rw [he]; simp [hu]
        by_contra hh
        exact hb u hu (incomp_of_not_lt hh (hB u hum) (hne u (mem_suffix hum)))
      let q:=A++(y::(b++c))
      have hL:l=A++b++y::c:=by rw [←hs,he,List.append_assoc]
      have hqm:q.Perm l:=by rw [hL]; exact move_perm A b c y
      have hp:l.Pairwise (fun x y=>¬y≤x):=ext_pairwise hl
      rw [hL] at hp
      have hq:q∈extensions S:=extension_of_perm hl hqm
        (pairwise_move_left hp (fun u hu=>not_upper_le_y hy (hbU u hu)))
      have hqh:gapHead v q=some y:=by
        apply gap_head_of_split ha
        intro u hu
        apply hB u
        rw [he]
        rcases List.mem_cons.mp hu with rfl|hu
        · simp
        · rcases List.mem_append.mp hu with hu|hu <;> simp [hu]
      have hm:y∈l:=by rw [hL];simp
      have her:q.erase y=l.erase y:=by
        have hnod:=ext_nodup hq
        change (A++(y::(b++c))).erase y=l.erase y
        rw [hL]
        exact erase_moved hnod
      refine ⟨q,mem_filter.mpr ⟨hq,⟨y,hqh,hy⟩⟩,l.idxOf y,?_,?_⟩
      · rw [←extension_len hl]; exact List.idxOf_lt_length_of_mem hm
      · simp [restore,hqh,her,restore_original hm]
theorem good_lower {S:Finset V} {v:V} (hv:v∉S)
    (hY:∃ y∈S,incomp v y) :
    extensionCount S ≤ (goodExtensions v S).card * S.card := by
  classical
  have h := Finset.card_le_card_of_surjOn (fun p:List V×ℕ=>restore v p.1 p.2)
    (s:=(goodExtensions v S) ×ˢ range S.card) (t:=extensions S)
    (by
      intro l hl
      obtain ⟨q,hq,j,hj,he⟩:=normalize hv hY hl
      exact ⟨(q,j),mem_product.mpr ⟨hq,mem_range.mpr hj⟩,he⟩)
  simpa [extensionCount] using h
#print axioms good_lower
end
end LER
