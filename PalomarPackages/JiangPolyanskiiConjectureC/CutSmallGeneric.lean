module
public import ProbUnion
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Finset.Powerset
@[expose] public section
namespace JiangPolyanskii
open Finset
open scoped BigOperators
noncomputable section
variable {Ω I:Type*} [Fintype Ω]
variable (S:Finset I)(H:Ω→I→Prop) [∀x i,Decidable (H x i)]

theorem cut_small_generic (k:ℕ)(p:ℝ)(hp:0≤p)
    (hjoint:∀ J⊆S,uniformProb Ω (fun x=>∀i∈J,H x i)≤p^J.card) :
    uniformProb Ω (fun x=>k≤(S.filter (H x)).card)≤(2:ℝ)^S.card*p^k :=by
  classical
  calc
    _ ≤ uniformProb Ω (fun x=>∃ J:↥(S.powersetCard k),∀i∈J.val,H x i):=by
      apply uniformProb_mono
      intro x hx
      obtain ⟨J,hJ,hc⟩:=Finset.exists_subset_card_eq hx
      have hJS:J⊆S:=hJ.trans (Finset.filter_subset _ _)
      exact ⟨⟨J,Finset.mem_powersetCard.mpr ⟨hJS,hc⟩⟩,
        fun i hi=>(Finset.mem_filter.mp (hJ hi)).2⟩
    _ ≤ ∑ J:↥(S.powersetCard k),uniformProb Ω (fun x=>∀i∈J.val,H x i):=uniformProb_union _
    _ ≤ ∑ _J:↥(S.powersetCard k),p^k :=by
      apply Finset.sum_le_sum
      intro J _
      obtain ⟨hJ,hc⟩:=Finset.mem_powersetCard.mp J.property
      simpa only [hc] using hjoint J.val hJ
    _ ≤ _ :=by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_coe,Finset.card_powersetCard]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hp _)
      exact_mod_cast Nat.choose_le_two_pow S.card k

#print axioms cut_small_generic
end
end JiangPolyanskii
