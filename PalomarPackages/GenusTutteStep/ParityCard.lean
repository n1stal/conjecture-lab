module
public import ParityFamily
@[expose] public section
namespace GenusTutteStep
open Finset Classical
noncomputable section

abbrev FixedWords {h:ℕ} (S:Finset (Fin h)) :=
  {w:Fin h→Bool // ∀i∈S,w i=true}
abbrev FixedParity {h:ℕ} (S:Finset (Fin h)) (p:Bool) :=
  {w:FixedWords S // parityBit w.val=p}

def fixedWordsEquiv {h:ℕ} (S:Finset (Fin h)) :
    FixedWords S ≃ (↥Sᶜ→Bool) where
  toFun w i := w.val i.val
  invFun f := ⟨fun i=>if hi:i∈S then true else f ⟨i,mem_compl.mpr hi⟩,by
    intro i hi; simp [hi]⟩
  left_inv := by
    intro w
    apply Subtype.ext
    funext i
    by_cases hi:i∈S
    · simp [hi,w.property i hi]
    · simp [hi]
  right_inv := by
    intro f
    funext i
    simp [mem_compl.mp i.property]

theorem fixedWords_card {h:ℕ} (S:Finset (Fin h)) :
    Fintype.card (FixedWords S)=2^(h-S.card) := by
  rw [Fintype.card_congr (fixedWordsEquiv S)]
  simp

def fixedWordsFlip {h:ℕ} (S:Finset (Fin h)) (j:Fin h) (hj:j∉S) :
    FixedWords S≃FixedWords S :=
  (flipEquiv j).subtypeEquiv (fun w=>by
    constructor <;> intro hw i hi
    · change flipBit j w i=true
      rw [flipBit_other (show i≠j from fun he=>hj (he ▸ hi)),hw i hi]
    · have hh : flipBit j w i=true := hw i hi
      rwa [flipBit_other (show i≠j from fun he=>hj (he ▸ hi))] at hh)

theorem fixedParity_eq {h:ℕ} (S:Finset (Fin h)) (j:Fin h) (hj:j∉S) :
    Fintype.card (FixedParity S false)=Fintype.card (FixedParity S true) := by
  apply Fintype.card_congr ((fixedWordsFlip S j hj).subtypeEquiv ?_)
  intro w
  change parityBit w.val=false ↔ parityBit (flipBit j w.val)=true
  rw [parity_flip]
  cases parityBit w.val <;> decide

theorem fixedParity_sum {h:ℕ} (S:Finset (Fin h)) :
    Fintype.card (FixedParity S false)+Fintype.card (FixedParity S true)=
      Fintype.card (FixedWords S) := by
  let e : ({w:FixedWords S // ¬parityBit w.val=false}) ≃ FixedParity S true :=
    (Equiv.refl _).subtypeEquiv (fun w=>by
      change ¬parityBit w.val=false ↔ parityBit w.val=true
      cases parityBit w.val <;> decide)
  let E : FixedParity S false ⊕ FixedParity S true ≃ FixedWords S :=
    (Equiv.sumCongr (Equiv.refl _) e.symm).trans
      (Equiv.sumCompl (fun w:FixedWords S=>parityBit w.val=false))
  simpa only [Fintype.card_sum] using Fintype.card_congr E

theorem fixedParity_card {h:ℕ} (S:Finset (Fin h)) (hs:S.card<h) (p:Bool) :
    Fintype.card (FixedParity S p)=2^(h-S.card-1) := by
  have hj : ∃j:Fin h,j∉S := by
    by_contra! hn
    have he : S=univ := eq_univ_of_forall hn
    simp [he] at hs
  obtain ⟨j,hj⟩ := hj
  have hEq := fixedParity_eq S j hj
  have hSum := fixedParity_sum S
  rw [fixedWords_card] at hSum
  rw [show h-S.card=(h-S.card-1)+1 by omega,pow_succ] at hSum
  cases p <;> omega

def meetEquiv {h L:ℕ} (aug p:Bool) (S:Finset (Fin h)) :
    ↥(parityMeet h L aug p S) ≃
      ((Fin (if aug then 1 else 0) × FixedWords S) ⊕ FixedParity S p) × Fin L where
  toFun e := by
    obtain ⟨⟨a,l⟩,he⟩ := e
    have hh := mem_parityMeet.mp he
    rcases a with ⟨tag,w⟩|⟨w,hwp⟩
    · exact (Sum.inl (tag,⟨w,hh⟩),l)
    · exact (Sum.inr ⟨⟨w,hh⟩,hwp⟩,l)
  invFun e := by
    obtain ⟨a,l⟩ := e
    rcases a with ⟨tag,⟨w,hw⟩⟩|⟨⟨w,hw⟩,hp⟩
    · exact ⟨(Sum.inl (tag,w),l),mem_parityMeet.mpr hw⟩
    · exact ⟨(Sum.inr ⟨w,hp⟩,l),mem_parityMeet.mpr hw⟩
  left_inv := by
    rintro ⟨⟨a,l⟩,he⟩
    rcases a with ⟨tag,w⟩|⟨w,hwp⟩ <;> rfl
  right_inv := by
    rintro ⟨a,l⟩
    rcases a with ⟨tag,⟨w,hw⟩⟩|⟨⟨w,hw⟩,hp⟩ <;> rfl

theorem meet_card_raw {h L:ℕ} (aug p:Bool) (S:Finset (Fin h)) :
    (parityMeet h L aug p S).card =
    ((if aug then 1 else 0)*2^(h-S.card)+Fintype.card (FixedParity S p))*L := by
  rw [←Fintype.card_coe,Fintype.card_congr (meetEquiv aug p S)]
  simp [fixedWords_card]

theorem parityMeet_card {h L:ℕ} (aug p:Bool) (S:Finset (Fin h)) (hs:S.card<h) :
    (parityMeet h L aug p S).card = (if aug then 3 else 1)*2^(h-S.card-1)*L := by
  rw [meet_card_raw,fixedParity_card S hs p]
  rw [show h-S.card=(h-S.card-1)+1 by omega,pow_succ]
  cases aug with
  | false => simp
  | true => simp; omega

theorem parityGround_card {h L:ℕ} (hh:0<h) (aug p:Bool) :
    Fintype.card (ParityGround h L aug p)=(if aug then 3 else 1)*2^(h-1)*L := by
  have he : parityMeet h L aug p ∅ = univ := by ext x; simp
  have hc := parityMeet_card (h:=h) (L:=L) aug p ∅ (by simpa using hh)
  rw [he,card_univ] at hc
  simpa using hc

theorem parityH_card {h L:ℕ} (hh:2≤h) (aug p:Bool) (i:Fin h) :
    (parityH h L aug p i).card=(if aug then 3 else 1)*2^(h-2)*L := by
  have he : parityMeet h L aug p {i} = parityH h L aug p i := by ext x; simp
  have hc := parityMeet_card (h:=h) (L:=L) aug p {i} (by simp; omega)
  rw [he] at hc
  simpa [show h-1-1=h-2 by omega] using hc

theorem parityH_inter_card {h L:ℕ} (hh:3≤h) (aug p:Bool) (i j:Fin h) (hij:i≠j) :
    (parityH h L aug p i∩parityH h L aug p j).card=(if aug then 3 else 1)*2^(h-3)*L := by
  have he : parityMeet h L aug p {i,j} = parityH h L aug p i∩parityH h L aug p j := by
    ext x; simp
  have hc := parityMeet_card (h:=h) (L:=L) aug p {i,j} (by simp [hij]; omega)
  rw [he] at hc
  simpa [hij,show h-2-1=h-3 by omega] using hc

end
end GenusTutteStep
