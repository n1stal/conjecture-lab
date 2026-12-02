module
public import LERCount
@[expose] public section
open Finset
namespace LER
set_option linter.unusedSectionVars false
section
variable {V:Type*} [PartialOrder V] [DecidableEq V] [DecidableRel ((·≤·):V→V→Prop)]
lemma all_comparable_eq {S:Finset V} {v:V} (hv:v∉S) (hcomp:∀ u∈S,¬incomp v u) :
    extensionCount (insert v S)=extensionCount S := by
  classical
  have hsurj : Set.SurjOn (canonical v) (↑(extensions S):Set (List V))
      (↑(extensions (insert v S)):Set (List V)) := by
    intro l hl
    have hL:l∈extensions (insert v S):=hl
    have hvm:v∈l:=(ext_mem hL).mpr (by simp)
    obtain ⟨A,u,B,he,hu,_⟩:=split_first (p:=fun u=>u=v) ⟨v,hvm,rfl⟩
    subst u
    have hE:l.erase v∈extensions S:=by simpa [hv] using ext_erase hL v
    have hnod:=ext_nodup hL
    rw [he] at hnod
    have hna:v∉A:=by
      intro h
      exact (List.nodup_append.mp hnod).2.2 _ h _ (by simp) rfl
    have hnb:v∉B:=(List.nodup_cons.mp (List.nodup_append.mp hnod).2.1).1
    have her:l.erase v=A++B:=by rw [he,List.erase_append_right _ hna,List.erase_cons_head]
    have hq:A++B∈extensions S:=her ▸ hE
    have hp:=ext_pairwise hL
    rw [he] at hp
    have ha:∀ u∈A,u<v:=by
      intro u hu
      have hnot:¬v≤u:=(List.pairwise_append.mp hp).2.2 _ hu _ (by simp)
      have hmem:u∈S:=(ext_mem hq).mp (List.mem_append_left B hu)
      by_contra h
      exact hcomp u hmem ⟨hnot,fun hle=> h (lt_of_le_of_ne hle (by
        intro he; subst u; exact hna hu))⟩
    have hb:∀ u∈B,¬u<v:=by
      intro u hu
      exact fun h=>(List.pairwise_cons.mp (List.pairwise_append.mp hp).2.1).1 _ hu h.le
    refine ⟨l.erase v,hE,?_⟩
    have hAlast:∀ h:A≠[], A.getLast h<v:=fun h=>ha _ (List.getLast_mem h)
    change canonical v (l.erase v)=l
    rw [her,canonical,cut_id_append v A B hAlast hb,suffix_id_append v A B hAlast hb,←he]
  have h1:=Finset.card_le_card_of_surjOn (canonical v) hsurj
  have h2:=count_extra hv
  unfold extensionCount at *
  omega
lemma relative_gap_of_gt {S:Finset V} {v:V} (hv:v∉S)
    (hgt:extensionCount S < extensionCount (insert v S)) :
    (S.card+1)*extensionCount S ≤ S.card*extensionCount (insert v S) := by
  classical
  apply relative_gap hv
  by_contra! h
  have he:=all_comparable_eq hv h
  omega
lemma sharp_lower {V:Type*} [Fintype V] [PartialOrder V] [DecidableEq V] [DecidableRel ((·≤·):V→V→Prop)]
    (v:V) (c:ℕ) (hpos:0<extensionCount ((univ:Finset V).erase v))
    (hr:c*extensionCount (univ:Finset V)=(c+1)*extensionCount ((univ:Finset V).erase v)) :
    c+1≤Fintype.card V := by
  let S:=(univ:Finset V).erase v
  let a:=extensionCount S
  let b:=extensionCount (univ:Finset V)
  have hi:insert v S=univ:=insert_erase (mem_univ v)
  have hva:v∉S:=notMem_erase _ _
  have hgt:a<b:=by
    by_contra! h
    have hh:=Nat.mul_le_mul_left c h
    change c*b=(c+1)*a at hr
    rw [hr,Nat.add_mul,Nat.one_mul] at hh
    change 0<a at hpos
    omega
  have h:=relative_gap_of_gt hva (by simpa [hi] using hgt)
  rw [hi] at h
  have h1:S.card*a+a≤S.card*b:=by
    simpa [a,b,Nat.add_mul] using h
  have h2:c*b=c*a+a:=by simpa [a,b,Nat.add_mul] using hr
  have h3:c≤S.card:=by
    by_contra! hh
    have hb:a<b:=hgt
    have h4:0<b-a:=Nat.sub_pos_of_lt hb
    have he:a=c*(b-a):=by
      rw [Nat.mul_sub_left_distrib]
      omega
    have hf:a≤S.card*(b-a):=by
      rw [Nat.mul_sub_left_distrib]
      omega
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right hh h4)) (he.symm.trans_le hf)
  have hcard:S.card=Fintype.card V-1:=by simp [S]
  have hV:0<Fintype.card V:=Fintype.card_pos_iff.mpr ⟨v⟩
  omega
#print axioms sharp_lower
end
end LER
