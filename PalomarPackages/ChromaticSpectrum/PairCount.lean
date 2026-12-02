module
public import SpectrumModel
@[expose] public section
namespace ChromaticSpectrum
open scoped BigOperators

def PairChoice {k q : ℕ} (c : Fin k ↪ Fin q) (A B : Finset (Fin k)) :=
  {p : Fin q × Fin q // p.1∉A.image c ∧ p.2∉B.image c ∧ p.1≠p.2}

noncomputable instance pairChoiceFintype {k q : ℕ} (c : Fin k ↪ Fin q) (A B : Finset (Fin k)) :
    Fintype (PairChoice c A B) := by
  classical
  unfold PairChoice
  infer_instance

def allowedPairEquiv {q : ℕ} (A B : Finset (Fin q)) :
    ({x : Fin q // x∉A} × {y : Fin q // y∉B}) ≃
      ({p:Fin q×Fin q // p.1∉A ∧ p.2∉B ∧ p.1≠p.2} ⊕ {x:Fin q // x∉A∪B}) where
  toFun p := if h:p.1.val=p.2.val then Sum.inr ⟨p.1.val,by
    simp only [Finset.mem_union,not_or]
    exact ⟨p.1.property,h.symm ▸ p.2.property⟩⟩ else Sum.inl ⟨(p.1.val,p.2.val),p.1.property,p.2.property,h⟩
  invFun p := match p with
    | Sum.inl x => (⟨x.val.1,x.property.1⟩,⟨x.val.2,x.property.2.1⟩)
    | Sum.inr x => (⟨x.val,fun hx=>x.property (Finset.mem_union_left _ hx)⟩,
        ⟨x.val,fun hx=>x.property (Finset.mem_union_right _ hx)⟩)
  left_inv p := by
    dsimp
    split_ifs with h
    · apply Prod.ext
      · rfl
      · exact Subtype.ext h
    · rfl
  right_inv p := by
    cases p with
    | inl p => simp [p.property.2.2]
    | inr p => simp

theorem complement_card {q : ℕ} (A : Finset (Fin q)) :
    Nat.card {u : Fin q // u∉A} = q-A.card := by
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl (fun u:Fin q=>u∈A),Fintype.card_coe,Fintype.card_fin]

theorem allowed_pair_count {q : ℕ} (A B : Finset (Fin q)) :
    (Nat.card {p:Fin q×Fin q // p.1∉A ∧ p.2∉B ∧ p.1≠p.2}:ℝ) =
      ((q:ℝ)-A.card)*((q:ℝ)-B.card)-((q:ℝ)-(A∪B).card) := by
  classical
  have h := Nat.card_congr (allowedPairEquiv A B)
  rw [Nat.card_prod,Nat.card_sum,complement_card,complement_card,complement_card] at h
  have hA : A.card≤q := by simpa using Finset.card_le_univ A
  have hB : B.card≤q := by simpa using Finset.card_le_univ B
  have hU : (A∪B).card≤q := by simpa using Finset.card_le_univ (A∪B)
  have hr := congrArg (fun u:ℕ => (u:ℝ)) h
  push_cast [Nat.cast_sub hA,Nat.cast_sub hB,Nat.cast_sub hU] at hr
  linarith

theorem pair_choice_count {k q : ℕ} (c : Fin k ↪ Fin q) (A B : Finset (Fin k)) :
    (Nat.card (PairChoice c A B):ℝ) =
      ((q:ℝ)-A.card)*((q:ℝ)-B.card)-((q:ℝ)-(A∪B).card) := by
  classical
  have h := allowed_pair_count (A.image c) (B.image c)
  change (Nat.card (PairChoice c A B):ℝ)=_ at h
  simpa [Finset.card_image_of_injective _ c.injective,←Finset.image_union] using h

end ChromaticSpectrum
