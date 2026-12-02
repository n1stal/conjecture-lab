module
public import LERNormalize
@[expose] public section
open Finset
namespace LER
set_option linter.unusedSectionVars false
section
variable {V:Type*} [PartialOrder V] [DecidableEq V] [DecidableRel ((·≤·):V→V→Prop)]
lemma insert_from_split {S:Finset V} {v:V} (hv:v∉S) {A B:List V}
    (hl:A++B∈extensions S)
    (ha:∀ u∈A,¬v≤u) (hb:∀ u∈B,¬u≤v) :
    A++v::B ∈ extensions (insert v S) := by
  have hn:v∉A++B:=fun h=>hv ((ext_mem hl).mp h)
  have hp := List.perm_middle (l₁:=A) (l₂:=B) (a:=v)
  refine (mem_extensions _ _).mpr
    ⟨hp.nodup_iff.mpr (List.nodup_cons.mpr ⟨hn,ext_nodup hl⟩),?_,?_⟩
  · rw [List.toFinset_eq_of_perm _ _ hp,List.toFinset_cons,(mem_extensions _ _).mp hl |>.2.1]
  · have h:=List.pairwise_append.mp (ext_pairwise hl)
    rw [List.pairwise_append,List.pairwise_cons]
    refine ⟨h.1,⟨hb,h.2.1⟩,?_⟩
    intro a ha' b hb'
    rcases List.mem_cons.mp hb' with rfl|hmem
    · exact ha a ha'
    · exact h.2.2 a ha' b hmem
lemma erase_from_split {S:Finset V} {v:V} (hv:v∉S) {A B:List V}
    (hl:A++B∈extensions S) :
    (A++v::B).erase v=A++B := by
  have hn:v∉A:=fun h=>hv ((ext_mem hl).mp (List.mem_append_left B h))
  rw [List.erase_append_right _ hn,List.erase_cons_head]
lemma cut_not_ge {S:Finset V} {v:V} (hv:v∉S) {l:List V} (hl:l∈extensions S) :
    ∀ u∈cut v l,¬v≤u := by
  intro u hu h
  have hne:u≠v:=fun he=>hv (he ▸ (ext_mem hl).mp (mem_cut hu))
  exact cut_no_upper (ext_pairwise hl) hu (lt_of_le_of_ne h hne.symm)
lemma suffix_not_le {S:Finset V} {v:V} (hv:v∉S) {l:List V} (hl:l∈extensions S) :
    ∀ u∈suffix v l,¬u≤v := by
  intro u hu h
  have hne:u≠v:=fun he=>hv (he ▸ (ext_mem hl).mp (mem_suffix hu))
  exact suffix_nonlower v l hu (lt_of_le_of_ne h hne)
def canonical (v:V) (l:List V) : List V :=
  cut v l++v::suffix v l
def extra (v:V) (l:List V) : List V :=
  match suffix v l with
  | [] => canonical v l
  | y::b => cut v l++y::v::b
lemma canonical_mem {S:Finset V} {v:V} (hv:v∉S) {l:List V} (hl:l∈extensions S) :
    canonical v l∈extensions (insert v S) := by
  apply insert_from_split hv
  · rwa [split_cut]
  · exact cut_not_ge hv hl
  · exact suffix_not_le hv hl
lemma canonical_erase {S:Finset V} {v:V} (hv:v∉S) {l:List V} (hl:l∈extensions S) :
    (canonical v l).erase v=l := by
  unfold canonical
  rw [erase_from_split hv (by rwa [split_cut]),split_cut]
lemma exists_extra_split {v:V} {l:List V} (hg:good v l) :
    ∃ y b, suffix v l=y::b ∧ incomp v y := by
  obtain ⟨y,hy,hyc⟩:=hg
  cases he:suffix v l with
  | nil=>simp [gapHead,he] at hy
  | cons z b =>
    simp [gapHead,he] at hy
    subst z
    exact ⟨y,b,rfl,hyc⟩
lemma extra_mem_erase {S:Finset V} {v:V} (hv:v∉S) {l:List V} (hl:l∈goodExtensions v S) :
    extra v l∈extensions (insert v S) ∧ (extra v l).erase v=l := by
  obtain ⟨hL,hG⟩:=mem_filter.mp hl
  obtain ⟨y,b,hs,hy⟩:=exists_extra_split hG
  let A:=cut v l++[y]
  have hsplit:A++b=l:=by
    have h:=split_cut v l
    rw [hs] at h
    simpa [A,List.append_assoc] using h
  have hl':A++b∈extensions S:=hsplit ▸ hL
  have ha:∀ u∈A,¬v≤u:=by
    intro u hu
    rcases List.mem_append.mp hu with hu|hu
    · exact cut_not_ge hv hL u hu
    · have he:=List.mem_singleton.mp hu
      exact he.symm ▸ hy.1
  have hb:∀ u∈b,¬u≤v:=by
    intro u hu
    apply suffix_not_le hv hL u
    simp [hs,hu]
  have he: extra v l=A++v::b:=by simp [extra,hs,A,List.append_assoc]
  rw [he]
  exact ⟨insert_from_split hv hl' ha hb, (erase_from_split hv hl').trans hsplit⟩
lemma extra_ne_canonical {v:V} {l:List V} (hg:good v l) :
    extra v l≠canonical v l := by
  obtain ⟨y,b,hs,hy⟩:=exists_extra_split hg
  intro h
  simp only [extra,hs,canonical,List.append_cancel_left_eq,List.cons.injEq] at h
  exact hy.1 (h.1.symm ▸ le_rfl)
theorem count_extra {S:Finset V} {v:V} (hv:v∉S) :
    extensionCount S +(goodExtensions v S).card ≤ extensionCount (insert v S) := by
  classical
  let C:=(extensions S).image (canonical v)
  let E:=(goodExtensions v S).image (extra v)
  have hC:C.card=(extensions S).card:=Finset.card_image_of_injOn (by
    intro l hl m hm he
    have hh:=congrArg (fun z:List V=>z.erase v) he
    rwa [canonical_erase hv hl,canonical_erase hv hm] at hh)
  have hE:E.card=(goodExtensions v S).card:=Finset.card_image_of_injOn (by
    intro l hl m hm he
    have hh:=congrArg (fun z:List V=>z.erase v) he
    rwa [(extra_mem_erase hv hl).2,(extra_mem_erase hv hm).2] at hh)
  have hdis:Disjoint C E:=Finset.disjoint_left.mpr (by
    intro l hcl hel
    obtain ⟨p,hp,rfl⟩:=mem_image.mp hcl
    obtain ⟨q,hq,he⟩:=mem_image.mp hel
    have hqeq:=congrArg (fun z:List V=>z.erase v) he
    rw [(extra_mem_erase hv hq).2,canonical_erase hv hp] at hqeq
    subst q
    exact extra_ne_canonical (mem_filter.mp hq).2 he)
  have hsub:C∪E⊆extensions (insert v S):=by
    intro l hl
    rcases mem_union.mp hl with hl|hl
    · obtain ⟨p,hp,rfl⟩:=mem_image.mp hl
      exact canonical_mem hv hp
    · obtain ⟨p,hp,rfl⟩:=mem_image.mp hl
      exact (extra_mem_erase hv hp).1
  have h := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis,hC,hE] at h
  exact h
theorem relative_gap {S:Finset V} {v:V} (hv:v∉S) (hY:∃ y∈S,incomp v y) :
    (S.card+1)*extensionCount S ≤ S.card*extensionCount (insert v S) := by
  have h1:=good_lower hv hY
  have h2:=count_extra hv
  have h3:=Nat.mul_le_mul_left S.card h2
  rw [Nat.mul_add] at h3
  rw [Nat.add_mul,Nat.one_mul]
  have h4:S.card*(goodExtensions v S).card≥extensionCount S:=by simpa [Nat.mul_comm] using h1
  omega
#print axioms relative_gap
end
end LER
