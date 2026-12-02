module
public import PermCount
@[expose] public section
open scoped BigOperators
namespace JiangPolyanskii
noncomputable section
variable {Ω:Type*} [Fintype Ω]

theorem uniformProb_nonneg (P:Ω→Prop) : 0≤uniformProb Ω P := by
  classical
  rw [uniformProb_eq_card]
  positivity

theorem uniformProb_mono (P Q:Ω→Prop) (h:∀ x,P x→Q x) :
    uniformProb Ω P≤uniformProb Ω Q := by
  classical
  rw [uniformProb_eq_card,uniformProb_eq_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Fintype.card_le_of_injective
    (fun x:{x:Ω // P x} => (⟨x.val,h x.val x.property⟩:{x:Ω // Q x}))
    (fun _ _ he=>Subtype.ext (congrArg (fun x:{x:Ω // Q x}=>x.val) he))

theorem uniformProb_union {ι:Type*} [Fintype ι] (P:ι→Ω→Prop) :
    uniformProb Ω (fun x=>∃i,P i x)≤∑ i,uniformProb Ω (P i) := by
  classical
  rw [uniformProb_eq_card]
  simp_rw [uniformProb_eq_card,div_eq_mul_inv]
  rw [←Finset.sum_mul]
  simp only [←div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ (by positivity)
  norm_cast
  rw [←Fintype.card_sigma]
  apply Fintype.card_le_of_injective
    (fun x:{x:Ω // ∃i,P i x} => (⟨x.property.choose,⟨x.val,x.property.choose_spec⟩⟩:Σ i,{x:Ω // P i x}))
  intro x y h
  exact Subtype.ext (congrArg (fun z:Σ i,{x:Ω // P i x}=>z.2.val) h)

theorem uniformProb_union_two (P Q:Ω→Prop) :
    uniformProb Ω (fun x=>P x∨Q x)≤uniformProb Ω P+uniformProb Ω Q := by
  classical
  let R : Bool→Ω→Prop := fun b=>if b then P else Q
  have h : (fun x=>P x∨Q x) = (fun x=>∃b,R b x) := by
    funext x; apply propext
    constructor
    · rintro (h|h)
      · exact ⟨true,h⟩
      · exact ⟨false,h⟩
    · rintro ⟨b,h⟩
      cases b <;> simp [R] at h
      · exact Or.inr h
      · exact Or.inl h
  rw [h]
  have hh:=uniformProb_union R
  simpa [R,Fintype.sum_bool,add_comm] using hh

theorem uniformProb_lt_one_exists_not [Nonempty Ω] (P:Ω→Prop)
    (h:uniformProb Ω P<1) : ∃ x,¬P x := by
  classical
  by_contra hn
  push Not at hn
  rw [uniformProb_eq_card] at h
  have he:Fintype.card {x:Ω // P x}=Fintype.card Ω :=
    Fintype.card_congr ⟨Subtype.val,fun x=>⟨x,hn x⟩,fun _=>rfl,fun _=>rfl⟩
  rw [he,div_self (by exact_mod_cast Fintype.card_ne_zero)] at h
  exact lt_irrefl _ h

end
end JiangPolyanskii
