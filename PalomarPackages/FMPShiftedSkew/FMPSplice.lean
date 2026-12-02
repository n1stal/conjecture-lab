module
public import FMPPath
@[expose] public section
namespace FMPShifted
noncomputable section
open Finset
set_option linter.unusedSectionVars false

def splice (H K:Finset ℕ) (t:ℕ):Finset ℕ :=
  H.filter (·<t) ∪ K.filter (t≤·)

theorem splice_prefix (H K:Finset ℕ) (t u:ℕ) (hu:u≤t):
    (splice H K t).filter (·<u)=H.filter (·<u) := by
  ext a
  simp only [splice,mem_filter,mem_union]
  constructor
  · rintro ⟨⟨h,_⟩|⟨_,h⟩,ha⟩
    · exact ⟨h,ha⟩
    · omega
  · intro h
    exact ⟨Or.inl ⟨h.1,lt_of_lt_of_le h.2 hu⟩,h.2⟩

theorem splice_tail (H K:Finset ℕ) (t:ℕ):
    (splice H K t).filter (t≤·)=K.filter (t≤·) := by
  ext a
  simp only [splice,mem_filter,mem_union]
  constructor
  · rintro ⟨⟨_,h⟩|⟨h,_⟩,ha⟩
    · omega
    · exact ⟨h,ha⟩
  · intro h
    exact ⟨Or.inr h,h.2⟩

theorem splice_twice (H K:Finset ℕ) (t:ℕ):
    splice (splice H K t) (splice K H t) t=H := by
  change (splice H K t).filter (·<t) ∪ (splice K H t).filter (t≤·)=H
  rw [splice_prefix H K t t le_rfl,splice_tail K H t]
  ext a
  simp only [mem_union,mem_filter]
  by_cases h:a<t <;> simp [h,show t≤a ↔ ¬ a<t by omega]

theorem splice_card (H K:Finset ℕ) (t:ℕ):
    (splice H K t).card=(H.filter (·<t)).card+(K.filter (t≤·)).card := by
  unfold splice
  rw [card_union_of_disjoint]
  rw [disjoint_left]
  intro a ha hb
  have h1:=(mem_filter.mp ha).2
  have h2:=(mem_filter.mp hb).2
  omega

theorem card_split_step (H:Finset ℕ) (t:ℕ):
    (H.filter (·<t)).card+(H.filter (t≤·)).card=H.card := by
  simpa [Nat.not_lt] using card_filter_add_card_filter_not (s:=H) (p:=fun x=>x<t)

def splicePath {P Q U V:Point} (H:NEPath P Q) (K:NEPath U V) (t:ℕ)
    (hH:within P Q t) (hK:within U V t)
    (hx:pathX P H.val t=pathX U K.val t) : NEPath P V := by
  have hxH:=pathX_bounds P Q H t hH
  have hxK:=pathX_bounds U V K t hK
  have hyH:=pathY_bounds P Q H t hH
  have hyK:=pathY_bounds U V K t hK
  have hy:pathY P H.val t=pathY U K.val t:=by unfold pathY;rw [hx]
  refine ⟨splice H.val K.val t,?_,?_,by omega,by omega⟩
  · intro a ha
    simp only [splice,mem_union,mem_filter] at ha
    rcases ha with ha|ha
    · have hh:=mem_Ico.mp (H.property.1 ha.1)
      exact mem_Ico.mpr ⟨hh.1,lt_of_lt_of_le ha.2 hK.2⟩
    · have hk:=mem_Ico.mp (K.property.1 ha.1)
      exact mem_Ico.mpr ⟨hH.1.trans ha.2,hk.2⟩
  · rw [splice_card]
    have h:=card_split_step K.val t
    have hh:=K.property.2.1
    have hle:=K.property.2.2.1
    unfold pathX at hx
    omega
@[simp] theorem splicePath_val {P Q U V:Point} (H:NEPath P Q) (K:NEPath U V) (t:ℕ)
    (hH:within P Q t) (hK:within U V t)
    (hx:pathX P H.val t=pathX U K.val t):
    (splicePath H K t hH hK hx).val=splice H.val K.val t := rfl

theorem splicePath_prefix {P Q U V:Point} (H:NEPath P Q) (K:NEPath U V) (t u:ℕ)
    (hH:within P Q t) (hK:within U V t)
    (hx:pathX P H.val t=pathX U K.val t) (hu:u≤t):
    pathX P (splicePath H K t hH hK hx).val u=pathX P H.val u := by
  simp only [splicePath_val,pathX,splice_prefix _ _ _ _ hu]

end
end FMPShifted
