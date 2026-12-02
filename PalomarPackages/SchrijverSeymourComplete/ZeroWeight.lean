module
public import ZeroConnectivity
public import Mathlib.GroupTheory.OrderOfElement
@[expose] public section
noncomputable section
open Set Submodule BigOperators Module
namespace DeterminantalKneser
variable {K E G : Type*} [Field K] [CharZero K] [Fintype E] [DecidableEq E]
variable [AddCommGroup G] [Fintype G] [DecidableEq G] {r:ℕ}
set_option linter.unusedSectionVars false

/-- A base whose quotient-class counts are multiples of |G| has sum in the stabilizer. -/
theorem fiber_div_weight_zero (B:Finset E) (w:E→G) (H:AddSubgroup G)
    (hdiv:∀ j:G⧸H,Fintype.card G∣fiberCount B ((QuotientAddGroup.mk' H) ∘ w) j) :
    (QuotientAddGroup.mk' H) (∑ e∈B,w e)=0 := by
  classical
  let q := QuotientAddGroup.mk' H
  rw [map_sum]
  calc
    ∑ e∈B,q (w e) = ∑ j:G⧸H,∑ e∈B.filter (fun e=>q (w e)=j), q (w e) := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (g:=fun e=>q (w e)) (s:=B) (t:=Finset.univ) (fun _ _=>Finset.mem_univ _) (fun e=>q (w e))
    _ = ∑ j:G⧸H,fiberCount B (q ∘ w) j • j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_congr rfl (g:=fun _=>j) (fun e he=>(Finset.mem_filter.mp he).2)]
      simp [fiberCount]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      obtain ⟨k,hk⟩ := hdiv j
      obtain ⟨g,rfl⟩ := QuotientAddGroup.mk'_surjective H j
      rw [hk, ← map_nsmul, Nat.mul_comm, mul_nsmul, card_nsmul_eq_zero, map_zero]

theorem dual_card_same (M:Matroid E) (hE:M.E=univ) (w:E→G) :
    (matroidBaseSums M✶ w).card=(matroidBaseSums M w).card := by
  rw [dual_baseSums M hE w]
  exact Finset.card_image_of_injective _ (fun a b he=>sub_right_injective he)

/-- Binary-valued weight of a base is its intersection card with the one-class. -/
theorem binary_sum {J:Type*} [AddCommMonoid J] [One J] (B A:Finset E) :
    ∑ e∈B,(if e∈A then (1:J) else 0) = (B∩A).card • (1:J) := by
  rw [← Finset.sum_filter]
  have he : B.filter (fun e=>e∈A)=B∩A := by ext; simp
  rw [he]; simp

end DeterminantalKneser
