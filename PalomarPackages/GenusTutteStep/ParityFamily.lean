module
public import FullAssignment
@[expose] public section
namespace GenusTutteStep
open Finset
noncomputable section

def parityBit {h:ℕ} (w:Fin h→Bool) : Bool :=
  decide ((∑ i, if w i then (1:ℕ) else 0) % 2 = 1)

theorem parity_flip {h:ℕ} (i:Fin h) (w:Fin h→Bool) :
    parityBit (flipBit i w) = !parityBit w := by
  have hs : (∑ j ∈ univ.erase i, if flipBit i w j then (1:ℕ) else 0) =
      (∑ j ∈ univ.erase i, if w j then (1:ℕ) else 0) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [flipBit_other (Finset.ne_of_mem_erase hj)]
  have h₁ := Finset.sum_erase_add (s := (univ:Finset (Fin h)))
    (fun j => if flipBit i w j then (1:ℕ) else 0) (Finset.mem_univ i)
  have h₂ := Finset.sum_erase_add (s := (univ:Finset (Fin h)))
    (fun j => if w j then (1:ℕ) else 0) (Finset.mem_univ i)
  rw [flipBit_same, hs] at h₁
  have hrel : ((∑ j : Fin h, if flipBit i w j then (1:ℕ) else 0)%2=1) ↔
      ¬((∑ j : Fin h, if w j then (1:ℕ) else 0)%2=1) := by
    cases hw:w i <;>
      simp only [hw,Bool.not_false,Bool.not_true,Bool.false_eq_true,
        ite_true,ite_false,Nat.add_zero] at h₁ h₂
    all_goals omega
  unfold parityBit
  simp only [hrel, decide_not]

abbrev ParityWords (h:ℕ) (p:Bool) := {w:Fin h→Bool // parityBit w=p}
abbrev ParityGround (h L:ℕ) (aug p:Bool) :=
  ((Fin (if aug then 1 else 0) × (Fin h→Bool)) ⊕ ParityWords h p) × Fin L

def parityWord {h L:ℕ} {aug p:Bool} (e:ParityGround h L aug p) : Fin h→Bool :=
  match e.1 with
  | Sum.inl a => a.2
  | Sum.inr a => a.val

def parityH (h L:ℕ) (aug p:Bool) (i:Fin h) : Finset (ParityGround h L aug p) :=
  univ.filter (fun e=>parityWord e i=true)

def parityMeet (h L:ℕ) (aug p:Bool) (S:Finset (Fin h)) : Finset (ParityGround h L aug p) :=
  univ.filter (fun e=>∀i∈S,parityWord e i=true)

@[simp] theorem mem_parityH {h L:ℕ} {aug p:Bool} {i:Fin h} {e:ParityGround h L aug p} :
    e∈parityH h L aug p i ↔ parityWord e i=true := by simp [parityH]

@[simp] theorem mem_parityMeet {h L:ℕ} {aug p:Bool} {S:Finset (Fin h)} {e:ParityGround h L aug p} :
    e∈parityMeet h L aug p S ↔ ∀i∈S,parityWord e i=true := by simp [parityMeet]

theorem parity_word_realized {h L:ℕ} {aug p:Bool} (hL:0<L) (w:Fin h→Bool)
    (hw:aug=true ∨ parityBit w=p) :
    ∃ e:ParityGround h L aug p, parityWord e=w := by
  rcases hw with ha|hp
  · subst aug
    exact ⟨(Sum.inl (⟨0,by decide⟩,w),⟨0,hL⟩),rfl⟩
  · exact ⟨(Sum.inr ⟨w,hp⟩,⟨0,hL⟩),rfl⟩

theorem parity_allPatterns {h L:ℕ} (hL:0<L) (p:Bool) :
    allPatterns (parityH h L true p) := by
  intro w
  obtain ⟨e,he⟩ := parity_word_realized (h:=h) (L:=L) (aug:=true) (p:=p) hL w (Or.inl rfl)
  refine ⟨e,fun i=>?_⟩
  rw [←he]
  simp

theorem pure_parity (e:ParityGround h L false p) : parityBit (parityWord e)=p := by
  rcases e with ⟨a,l⟩
  rcases a with ⟨v,w⟩|⟨w,hw⟩
  · exact Fin.elim0 v
  · exact hw

def parityWordFlip {h:ℕ} (j:Fin h) : ParityWords h false≃ParityWords h true :=
  (flipEquiv j).subtypeEquiv (fun w=>by
    change parityBit w=false ↔ parityBit (flipBit j w)=true
    rw [parity_flip]
    cases parityBit w <;> decide)

def parityRelabel {h L:ℕ} (aug:Bool) (j:Fin h) :
    ParityGround h L aug false≃ParityGround h L aug true :=
  Equiv.prodCongr (Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) (flipEquiv j))
      (parityWordFlip j)) (Equiv.refl _)

theorem parityRelabel_word {h L:ℕ} (aug:Bool) (j:Fin h) (e:ParityGround h L aug false) :
    parityWord (parityRelabel aug j e) = flipBit j (parityWord e) := by
  rcases e with ⟨a,l⟩; rcases a <;> rfl

theorem proper_relabel {h L:ℕ} (aug:Bool) (j:Fin h) :
    ∃ e:ParityGround h L aug false≃ParityGround h L aug true,
      ∀i:Fin h, i≠j → (parityH h L aug false i).map e.toEmbedding=parityH h L aug true i := by
  refine ⟨parityRelabel aug j,?_⟩
  intro i hij
  ext a
  obtain ⟨b,rfl⟩ := (parityRelabel (L:=L) aug j).surjective a
  simp [parityRelabel_word, flipBit_other hij]

end
end GenusTutteStep
