module
public import LERModel
@[expose] public section
open Finset
namespace LER
set_option linter.unusedSectionVars false
section
variable {V:Type*} [PartialOrder V] [DecidableEq V] [DecidableRel ((·≤·):V→V→Prop)]
local instance : DecidableRel ((·<·):V→V→Prop) := fun x y=>decidable_of_iff (x≤y ∧ x≠y) lt_iff_le_and_ne.symm
def nonlower (v:V) (u:V) : Bool := decide (¬u<v)
def related (v:V) (u:V) : Bool := decide (¬incomp v u)
def cut (v:V) (l:List V) := l.rdropWhile (nonlower v)
def suffix (v:V) (l:List V) := l.rtakeWhile (nonlower v)
def gapHead (v:V) (l:List V) := (suffix v l).head?
def good (v:V) (l:List V) : Prop := ∃ y, gapHead v l = some y ∧ incomp v y
noncomputable instance decidableGood (v:V) (l:List V) : Decidable (good v l) := Classical.propDecidable _
lemma split_cut (v:V) (l:List V) : cut v l ++ suffix v l = l :=
  List.rdropWhile_append_rtakeWhile
lemma suffix_nonlower (v:V) (l:List V) {u:V} (hu:u∈suffix v l) : ¬u<v := by
  simpa [suffix,nonlower] using List.mem_rtakeWhile_imp hu
lemma cut_last_lower (v:V) (l:List V) (h:cut v l≠[]) : (cut v l).getLast h < v := by
  have hh := List.rdropWhile_last_not (nonlower v) l h
  simpa [cut,nonlower] using hh
lemma cut_no_upper {v:V} {l:List V} (hp:l.Pairwise (fun x y=>¬y≤x)) {u:V} (hu:u∈cut v l) : ¬v<u := by
  have hne : cut v l≠[] := List.ne_nil_of_mem hu
  have hz := cut_last_lower v l hne
  have hcut := hp.sublist (List.rdropWhile_prefix (nonlower v) l).sublist
  change (cut v l).Pairwise (fun x y=>¬y≤x) at hcut
  have hsplit := List.dropLast_append_getLast hne
  rw [←hsplit] at hu hcut
  intro h
  rcases List.mem_append.mp hu with hu|hu
  · exact (List.pairwise_append.mp hcut).2.2 u hu _ (by simp) (le_trans hz.le h.le)
  · have he := List.mem_singleton.mp hu
    exact (not_lt_of_ge hz.le) (he ▸ h)
lemma cut_id_append (v:V) (A B:List V)
    (ha: ∀ h:A≠[], A.getLast h <v) (hb:∀ u∈B, ¬u<v) :
    cut v (A++B)=A := by
  induction B using List.reverseRecOn with
  | nil =>
    by_cases h:A=[]
    · simp [h,cut]
    · rw [List.append_nil]
      unfold cut
      exact List.rdropWhile_eq_self_iff.mpr (fun hn=>by simpa [nonlower] using ha hn)
  | append_singleton B b ih =>
    rw [←List.append_assoc]
    unfold cut
    rw [List.rdropWhile_concat_pos]
    · apply ih
      intro u hu
      exact hb u (by simp [hu])
    · simpa [nonlower] using hb b (by simp)
lemma suffix_id_append (v:V) (A B:List V)
    (ha: ∀ h:A≠[], A.getLast h <v) (hb:∀ u∈B, ¬u<v) :
    suffix v (A++B)=B := by
  have h := split_cut v (A++B)
  rw [cut_id_append v A B ha hb,List.append_cancel_left_eq] at h
  exact h
lemma incomp_of_not_lt {v u:V} (hvu:¬v<u) (huv:¬u<v) (hne:u≠v) : incomp v u := by
  constructor
  · intro h
    exact hvu (lt_of_le_of_ne h (Ne.symm hne))
  · intro h
    exact huv (lt_of_le_of_ne h hne)
lemma not_y_le_lower {v y u:V} (hy:incomp v y) (hu:u<v) : ¬y≤u :=
  fun h => hy.2 (le_trans h hu.le)
lemma not_upper_le_y {v y u:V} (hy:incomp v y) (hu:v<u) : ¬u≤y :=
  fun h => hy.1 (le_trans hu.le h)
end
end LER
