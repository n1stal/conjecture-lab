module

public import BorgProof.BorgCrossWalsh
public import BorgProof.BorgCrossFrobenius
public import Mathlib.Data.Finset.Card

@[expose] public section

/-! Upper squared-entry bound for the rational Walsh multiplier on the actual
finite set family. This part does not require heredity. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset
open scoped BigOperators

namespace BorgCross
namespace Kernel
open Walsh

variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def up (A : Family α) : Family α := by
  classical
  exact Finset.univ.filter (fun T => ∃ C ∈ A, C ⊆ T)

lemma mem_up {A : Family α} {T : Finset α} :
    T ∈ up A ↔ ∃ C ∈ A, C ⊆ T := by
  classical
  simp [up]

def countUp (U : Family α) : ℚ := U.card

/-- N times a centered Boolean indicator. -/
def rawh (U : Family α) (T : Finset α) : ℚ :=
  if T ∈ U then cubeN α - countUp U else -countUp U

lemma sum_two_values (U : Family α) (a b : ℚ) :
    (∑ T : Finset α, if T ∈ U then a else b) =
      countUp U*a+(cubeN α-countUp U)*b := by
  classical
  have he : (Finset.univ.filter fun T : Finset α => T ∈ U) = U := by
    ext T; simp
  calc
    (∑ T : Finset α, if T ∈ U then a else b)
        = (∑ T : Finset α, ((if T ∈ U then a-b else 0)+b)) := by
            apply Finset.sum_congr rfl
            intro T _
            by_cases hT : T ∈ U <;> simp [hT]
    _ = countUp U*a+(cubeN α-countUp U)*b := by
          rw [Finset.sum_add_distrib, ←Finset.sum_filter, he]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          unfold countUp cubeN
          ring

lemma rawh_sum (U : Family α) : (∑ T : Finset α, rawh U T) = 0 := by
  unfold rawh
  rw [sum_two_values U]
  ring

lemma rawh_sq_sum (U : Family α) :
    (∑ T : Finset α, (rawh U T)^2) =
      cubeN α*countUp U*(cubeN α-countUp U) := by
  calc
    (∑ T : Finset α, (rawh U T)^2) =
        ∑ T : Finset α, if T ∈ U then (cubeN α-countUp U)^2 else (countUp U)^2 := by
          apply Finset.sum_congr rfl
          intro T _
          by_cases hT : T ∈ U <;> simp [rawh,hT]
    _ = _ := by rw [sum_two_values U]; ring

lemma wt_rawh_empty (U : Family α) : wt (rawh U) ∅ = 0 := by
  unfold wt
  simpa only [chi_empty_left,one_mul] using rawh_sum U

/-- Mask the full Walsh matrix to the original family, and leave zero rows
and columns outside it, so the eigenvectors can live on the full cube. -/
def masked (D : Family α) (h : Finset α → ℚ) (X Y : Finset α) : ℚ :=
  if X ∈ D ∧ Y ∈ D then K h X Y else 0

lemma masked_symm (D : Family α) (h : Finset α → ℚ) : Frob.Symm (masked D h) := by
  intro X Y
  unfold masked
  by_cases hx : X∈D <;> by_cases hy : Y∈D <;> simp [hx,hy,K_symm h X Y]

def overlap (D : Family α) (T : Finset α) : Family α :=
  D.filter (fun X => xorSet X T ∈ D)

lemma overlap_le (D : Family α) {T : Finset α} (hT : T ≠ ∅) :
    (overlap D T).card ≤ 2*M D := by
  classical
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hT
  let O := overlap D T
  have hp : (O.filter (fun X => i ∈ X)).card ≤ (star D i).card := by
    apply Finset.card_le_card
    intro X hX
    have hh := Finset.mem_filter.mp hX
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hh.1).1,hh.2⟩
  have hn : (O.filter (fun X => i ∉ X)).card ≤ (star D i).card := by
    apply Finset.card_le_card_of_injOn (flip T)
    · intro X hX
      have hh : X ∈ O ∧ i ∉ X := Finset.mem_filter.mp hX
      have hd := (Finset.mem_filter.mp hh.1).2
      apply Finset.mem_filter.mpr
      exact ⟨hd, by simp [hh.2,hi]⟩
    · exact (flip T).injective.injOn
  have hcard := Finset.card_filter_add_card_filter_not (s := O) (fun X => i ∈ X)
  have hstar := star_card_le D i
  change O.card ≤ 2*M D
  omega

lemma energy_masked (D : Family α) (h : Finset α → ℚ) :
    Frob.energy (masked D h) =
      ∑ T : Finset α, ((overlap D T).card:ℚ)*(wt h T)^2 := by
  classical
  unfold Frob.energy
  calc
    (∑ X : Finset α, ∑ Y : Finset α, (masked D h X Y)^2)
        = ∑ X : Finset α, ∑ T : Finset α,
            (if X ∈ D ∧ xorSet X T ∈ D then (wt h T)^2 else 0) := by
          apply Finset.sum_congr rfl
          intro X _
          have he := (flip X).sum_comp (fun Y : Finset α => (masked D h X Y)^2)
          rw [←he]
          apply Finset.sum_congr rfl
          intro T _
          have hX : xorSet X (xorSet X T) = T := by
            rw [xor_comm X (xorSet X T), xor_comm X T, xor_invol]
          simp only [flip_apply]
          rw [xor_comm T X]
          by_cases hd : X ∈ D ∧ xorSet X T ∈ D
          · simp [masked,hd,K,hX]
          · simp [masked,hd]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro T _
      have he :
          (Finset.univ.filter fun X : Finset α => X ∈ D ∧ xorSet X T ∈ D) =
            overlap D T := by
        ext X; simp [overlap]
      rw [←Finset.sum_filter, he]
      simp [nsmul_eq_mul]

theorem upper (D U : Family α) :
    Frob.energy (masked D (rawh U)) ≤
      2*(M D:ℚ)*(cubeN α)^2*countUp U*(cubeN α-countUp U) := by
  classical
  rw [energy_masked]
  calc
    (∑ T : Finset α, ((overlap D T).card:ℚ)*(wt (rawh U) T)^2)
        ≤ ∑ T : Finset α, (2*(M D:ℚ))*(wt (rawh U) T)^2 := by
          apply Finset.sum_le_sum
          intro T _
          by_cases ht : T = ∅
          · subst T
            simp [wt_rawh_empty]
          · have hcard : ((overlap D T).card:ℚ) ≤ 2*(M D:ℚ) := by
              exact_mod_cast overlap_le D ht
            exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    _ = _ := by
      rw [←Finset.mul_sum, Walsh.parseval, rawh_sq_sum]
      ring

lemma masked_eigen (D : Family α) (h v : Finset α → ℚ) (ev : ℚ)
    (hsupport : ∀ X, X ∉ D → v X = 0)
    (heig : ∀ X, (∑ Y : Finset α, K h X Y*v Y) = ev*v X)
    (X : Finset α) : Frob.act (masked D h) v X = ev*v X := by
  classical
  unfold Frob.act
  by_cases hx : X ∈ D
  · calc
      (∑ Y : Finset α, masked D h X Y*v Y)
          = ∑ Y : Finset α, K h X Y*v Y := by
            apply Finset.sum_congr rfl
            intro Y _
            by_cases hy : Y ∈ D <;> simp [masked,hx,hy,hsupport Y]
      _ = _ := heig X
  · simp [masked,hx,hsupport X hx]

end Kernel
end BorgCross
