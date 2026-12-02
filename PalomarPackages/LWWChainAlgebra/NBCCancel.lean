module
public import RelativeNBC
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
@[expose] public section
namespace LWWAlgebra
open Finset Classical
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {E:Type*} [Fintype E] [DecidableEq E] [LinearOrder E]

def active (M:Matroid E)(L U S:Finset E):Finset E :=
  (U\L).filter (fun e=>e∈cl M (L∪tail e S))

def toggle (e:E)(S:Finset E):Finset E:=if e∈S then S.erase e else insert e S

theorem toggle_subset {e:E}{S T:Finset E}(he:e∈T)(hS:S⊆T):toggle e S⊆T := by
  unfold toggle; split
  · exact (erase_subset _ _).trans hS
  · exact insert_subset he hS

theorem toggle_invol (e:E)(S:Finset E):toggle e (toggle e S)=S := by
  by_cases h:e∈S <;> simp [toggle,h,insert_erase,erase_insert]

theorem tail_toggle {e f:E}(h:e ≤ f)(S:Finset E):tail f (toggle e S)=tail f S := by
  ext x
  by_cases hx:x=e
  · subst x; simp [tail,not_lt_of_ge h]
  · by_cases he:e∈S <;> simp [tail,toggle,he,hx]

theorem active_toggle_ge (M:Matroid E)(L U S:Finset E){e f:E}(h:e ≤ f):
    f∈active M L U (toggle e S) ↔ f∈active M L U S := by
  simp only [active,mem_filter,tail_toggle h]

theorem active_good_iff (M:Matroid E)(L U S:Finset E)(h:S⊆U\L):
    good M L U S ↔ active M L U S=∅ := by
  unfold good
  simp only [h,true_and]
  constructor
  · intro hh
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    exact hh e (mem_filter.mp he).1 (mem_filter.mp he).2
  · intro hh e he hn
    have hm:e∈active M L U S:=mem_filter.mpr ⟨he,hn⟩
    rw [hh] at hm
    exact notMem_empty _ hm

theorem toggle_rank (M:Matroid E)(L U S:Finset E)(e:E)(he:e∈active M L U S):
    rk M (L∪toggle e S)=rk M (L∪S) := by
  have hc := (mem_filter.mp he).2
  have htail : tail e S⊆S.erase e := by
    intro x hx
    exact mem_erase.mpr ⟨ne_of_gt (mem_filter.mp hx).2,(mem_filter.mp hx).1⟩
  have hcl : e∈cl M (L∪S.erase e):=cl_mono M (union_subset_union Subset.rfl htail) hc
  have heq : rk M (insert e (L∪S.erase e))=rk M (L∪S.erase e) := rk_insert_cl M _ _ hcl
  by_cases h:e∈S
  · rw [toggle,ite_eq_left h,←heq]
    congr 1
    ext x
    simp only [mem_insert,mem_union,mem_erase]
    constructor
    · rintro (rfl|hx|⟨_,hx⟩)
      · exact Or.inr h
      · exact Or.inl hx
      · exact Or.inr hx
    · rintro (hx|hx)
      · exact Or.inr (Or.inl hx)
      · by_cases he:x=e
        · exact Or.inl he
        · exact Or.inr (Or.inr ⟨he,hx⟩)
  · rw [toggle,ite_eq_right h]
    have hS:S.erase e=S:=erase_eq_of_notMem h
    rw [hS] at heq
    rw [show L∪insert e S=insert e (L∪S) by ext x; simp [or_assoc,or_comm,or_left_comm],heq]

theorem sign_toggle (e:E)(S:Finset E):
    (-1:ℤ)^(toggle e S).card=-(-1:ℤ)^S.card := by
  by_cases he:e∈S
  · rw [toggle,ite_eq_left he,card_erase_of_mem he]
    have hp:S.card>0:=card_pos.mpr ⟨e,he⟩
    have hr:S.card=S.card-1+1:=by omega
    conv_rhs => rw [hr,pow_succ]
    ring
  · rw [toggle,ite_eq_right he,card_insert_of_notMem he,pow_succ];ring

theorem pivot_toggle (M:Matroid E)(L U S:Finset E)(h:(active M L U S).Nonempty):
    let e:=(active M L U S).max' h
    ∃ h' : (active M L U (toggle e S)).Nonempty, (active M L U (toggle e S)).max' h'=e := by
  intro e
  have he:e∈active M L U S:=max'_mem _ _
  have he':e∈active M L U (toggle e S):=(active_toggle_ge M L U S le_rfl).2 he
  let h':(active M L U (toggle e S)).Nonempty:=⟨e,he'⟩
  refine ⟨h',le_antisymm ?_ (le_max' _ _ he')⟩
  apply max'_le
  intro f hf
  by_contra hn
  have hef:e ≤ f:=(lt_of_not_ge hn).le
  have hfo: f∈active M L U S:=(active_toggle_ge M L U S hef).1 hf
  exact hn (le_max' _ _ hfo)

def badSets (M:Matroid E)(L U:Finset E):Finset (Finset E) :=
  (U\L).powerset.filter (fun S=>(active M L U S).Nonempty)

def badToggle (M:Matroid E)(L U S:Finset E):Finset E :=
  if h:(active M L U S).Nonempty then toggle ((active M L U S).max' h) S else S

theorem badToggle_mem (M:Matroid E)(L U S:Finset E)(h:S∈badSets M L U):
    badToggle M L U S∈badSets M L U := by
  have hh:= (mem_filter.mp h).2
  let e:=(active M L U S).max' hh
  have he:e∈U\L:=(mem_filter.mp (max'_mem _ _)).1
  obtain ⟨h',_⟩:=pivot_toggle M L U S hh
  unfold badToggle
  rw [dite_eq_left hh]
  exact mem_filter.mpr ⟨mem_powerset.mpr (toggle_subset he (mem_powerset.mp (mem_filter.mp h).1)),h'⟩

theorem badToggle_invol (M:Matroid E)(L U S:Finset E)(h:S∈badSets M L U):
    badToggle M L U (badToggle M L U S)=S := by
  have hh:= (mem_filter.mp h).2
  obtain ⟨h',he⟩:=pivot_toggle M L U S hh
  unfold badToggle
  rw [dite_eq_left hh,dite_eq_left h',he,toggle_invol]

def relativeTerm (M:Matroid E)(L S:Finset E)(t:ℤ):ℤ :=
  (-1:ℤ)^S.card * (-1:ℤ)^(rk M (L∪S)-rk M L) * t^(rk M (L∪S)-rk M L)

theorem relative_bad_neg (M:Matroid E)(L U S:Finset E)(t:ℤ)(h:S∈badSets M L U):
    relativeTerm M L (badToggle M L U S) t = -relativeTerm M L S t := by
  have hh:= (mem_filter.mp h).2
  unfold badToggle
  rw [dite_eq_left hh]
  unfold relativeTerm
  rw [toggle_rank M L U S _ (max'_mem _ _),sign_toggle]
  ring

theorem bad_sum_zero (M:Matroid E)(L U:Finset E)(t:ℤ):
    (∑ S∈badSets M L U,relativeTerm M L S t)=0 := by
  have he : (∑ S∈badSets M L U,relativeTerm M L S t)=
      (∑ S∈badSets M L U,-relativeTerm M L S t) := by
    rw [show (∑ S∈badSets M L U,-relativeTerm M L S t) =
      ∑ S∈badSets M L U,relativeTerm M L (badToggle M L U S) t by
        apply sum_congr rfl
        intro S h
        exact (relative_bad_neg M L U S t h).symm]
    symm
    apply sum_bij (fun S _=>badToggle M L U S)
    · intro S h; exact badToggle_mem M L U S h
    · intro S h T hT he
      have he':=congrArg (badToggle M L U) he
      rwa [badToggle_invol M L U S h,badToggle_invol M L U T hT] at he'
    · intro S h
      exact ⟨badToggle M L U S,badToggle_mem M L U S h,badToggle_invol M L U S h⟩
    · intro S h; rfl
  rw [sum_neg_distrib] at he
  omega

theorem relative_sum_good (M:Matroid E)(hG:M.E=Set.univ)(L U:Finset E)(t:ℤ):
    (∑ S∈(U\L).powerset,relativeTerm M L S t)=
    ∑ S∈(U\L).powerset.filter (good M L U),t^S.card := by
  have hsplit :(U\L).powerset = badSets M L U ∪ ((U\L).powerset.filter (good M L U)) := by
    ext S
    simp only [mem_powerset,mem_union,badSets,mem_filter]
    constructor
    · intro hS
      by_cases h:(active M L U S).Nonempty
      · exact Or.inl ⟨hS,h⟩
      · exact Or.inr ⟨hS,(active_good_iff M L U S hS).2 (not_nonempty_iff_eq_empty.mp h)⟩
    · rintro (h|h) <;> exact h.1
  have hdis : Disjoint (badSets M L U) ((U\L).powerset.filter (good M L U)) := by
    apply disjoint_left.mpr
    intro S hS hT
    have hg:good M L U S:=(mem_filter.mp hT).2
    have hempty:active M L U S=∅:=(active_good_iff M L U S hg.1).1 hg
    have hn: (active M L U S).Nonempty := (mem_filter.mp hS).2
    rw [hempty] at hn
    exact not_nonempty_empty hn
  nth_rw 1 [hsplit]
  rw [sum_union hdis,bad_sum_zero,zero_add]
  apply sum_congr rfl
  intro S hS
  have hg:good M L U S:=(mem_filter.mp hS).2
  unfold relativeTerm
  rw [good_rank M hG L U S hg,Nat.add_sub_cancel_left]
  have hsign:(-1:ℤ)^S.card*(-1:ℤ)^S.card=1:=by rw [←pow_add,←two_mul,pow_mul]; norm_num
  rw [hsign,one_mul]

end
end LWWAlgebra
