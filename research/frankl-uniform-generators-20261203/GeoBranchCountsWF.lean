import GeoBranchRealizationWF
open scoped BigOperators
noncomputable section
-- The selector and slot types are intentionally independent.
set_option linter.unusedSectionVars false
namespace FranklGeoBranch
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V] [DecidableEq I] [DecidableEq J] [DecidableEq V]

def occ {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] : ℕ :=
  (Finset.univ.filter P).card

theorem occ_mono {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    occ P ≤ Fintype.card α := Finset.card_filter_le _ _

theorem occ_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (P : α → Prop) (Q : β → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ a, P a ↔ Q (e a)) : occ P = occ Q := by
  rw [occ,occ,← Fintype.card_subtype,← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquiv e h)

theorem occ_sigma {α : Type*} [Fintype α] (β : α → Type*)
    [∀ a,Fintype (β a)] (P : (Σ a,β a)→Prop) [DecidablePred P]
    [∀ a, DecidablePred (fun b : β a => P ⟨a,b⟩)] :
    occ P = ∑ a, occ (fun b : β a => P ⟨a,b⟩) := by
  simp only [occ,Finset.card_filter]
  exact Fintype.sum_sigma (fun z => if P z then 1 else 0)

theorem occ_pi_mul {α : Type*} [Fintype α] [DecidableEq α]
    (β : α → Type*) [∀ a,Fintype (β a)] (i : α)
    (P : β i→Prop) [DecidablePred P] [DecidablePred (fun a : ∀ j,β j => P (a i))] :
    occ (fun a : ∀ j,β j => P (a i)) * Fintype.card (β i)
      = Fintype.card (∀ j,β j) * occ P := by
  classical
  let e := Equiv.piSplitAt i β
  let γ := (j : {j // j ≠ i}) → β j.val
  let e1 : (∀ j,β j) ≃ β i × γ := e
  have hp : ∀ a : (∀ j,β j), P (a i) ↔ P (e1 a).1 := by intro a; rfl
  rw [occ_equiv e1 (fun a => P (a i)) (fun z : β i × γ => P z.1) hp,Fintype.card_congr e1,Fintype.card_prod]
  have h : occ (fun z : β i × γ => P z.1) = occ P * Fintype.card γ := by
    rw [occ,occ,← Fintype.card_subtype,← Fintype.card_subtype]
    let f : {z : β i×γ // P z.1} ≃ {b : β i // P b} × γ :=
      { toFun := fun z => (⟨z.val.1,z.prop⟩,z.val.2)
        invFun := fun z => ⟨(z.1.val,z.2),z.1.prop⟩
        left_inv := by intro z; cases z; rfl
        right_inv := by intro z; cases z; rfl }
    rw [Fintype.card_congr f,Fintype.card_prod]
  rw [h]
  ring

theorem actual_occ (G : Finset I → J → Finset (Finset V)) (k : ℕ)
    (z : Ground I J V k) :
    ((actual G k).filter fun A => z ∈ A).card
      = occ (fun c : Config G k => z ∈ flatten G k c) := by
  classical
  unfold actual occ
  rw [Finset.card_filter,Finset.sum_map,Finset.card_filter]
  congr

theorem branch_sel_occ (G : Finset I → J → Finset (Finset V)) (k : ℕ) (i : I) :
    ((actual G k).filter fun A => Sum.inl i ∈ A).card
      = ∑ S : Selector I, if i ∈ S.val then (fibreRank G S)^k else 0 := by
  classical
  rw [actual_occ]
  unfold occ
  rw [Finset.card_filter]
  unfold Config
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro S _
  simp only [mem_flatten_sel]
  split_ifs with hh
  · simp [fibreRank]
  · simp

theorem branch_priv_occ (G : Finset I → J → Finset (Finset V)) (k : ℕ)
    (a : Fin k) (t : J) (x : V) :
    ((actual G k).filter fun A => Sum.inr (a,t,x) ∈ A).card
      = ∑ S : Selector I, occ (fun u : Local G S k => x ∈ (u a t).val) := by
  classical
  rw [actual_occ]
  unfold occ
  rw [Finset.card_filter]
  unfold Config
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro S _
  simp only [mem_flatten_priv,Finset.card_filter]

omit [Fintype V] in
theorem local_priv_mul (G : Finset I → J → Finset (Finset V)) (k : ℕ)
    (S : Selector I) (a : Fin k) (t : J) (x : V) :
    occ (fun u : Local G S k => x ∈ (u a t).val) * (G S.val t).card
     = (fibreRank G S)^k * ((G S.val t).filter fun A => x∈A).card := by
  classical
  let β (j : Fin k×J) := ↥(G S.val j.2)
  let e : Local G S k ≃ (∀ j : Fin k×J, β j) :=
    { toFun := fun u j => u j.1 j.2
      invFun := fun u a t => u (a,t)
      left_inv := by intro u; rfl
      right_inv := by intro u; funext j; cases j; rfl }
  let P : β (a,t) → Prop := fun A => x ∈ A.val
  have hh := occ_pi_mul β (a,t) P
  have he : occ (fun u : Local G S k => x ∈ (u a t).val)
      = occ (fun u : ∀ j,β j => P (u (a,t))) :=
    occ_equiv e _ _ (fun _ => Iff.rfl)
  have hP : occ P = ((G S.val t).filter fun A => x∈A).card := by
    rw [occ,←Fintype.card_subtype]
    let f : {b : β (a,t) // P b} ≃ ↥((G S.val t).filter fun A => x∈A) :=
      { toFun := fun z => ⟨z.val.val,Finset.mem_filter.mpr ⟨z.val.property,z.property⟩⟩
        invFun := fun z => ⟨⟨z.val,(Finset.mem_filter.mp z.prop).1⟩,(Finset.mem_filter.mp z.prop).2⟩
        left_inv := by intro z; rfl
        right_inv := by intro z; rfl }
    exact (Fintype.card_congr f).trans (Fintype.card_coe _)
  rw [he]
  rw [← Fintype.card_congr e,local_card,hP] at hh
  simpa [β] using hh

#print axioms branch_sel_occ
#print axioms branch_priv_occ
#print axioms local_priv_mul
end FranklGeoBranch
