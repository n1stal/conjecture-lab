module

public import BorgProof.BorgCrossDefinitions
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Finite Walsh algebra over the rationals, with *unnormalized* Fourier transform.
All matrix coefficients in the application may be integers. No analytic theorem
or prior Chvátal theorem is assumed. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset
open scoped BigOperators

namespace BorgCross
namespace Walsh
variable {α : Type*} [Fintype α] [DecidableEq α]

def xorSet (A B : Finset α) : Finset α := (A \ B) ∪ (B \ A)

@[simp] lemma mem_xorSet {A B : Finset α} {x : α} :
    x ∈ xorSet A B ↔ (x ∈ A ∧ x ∉ B) ∨ (x ∈ B ∧ x ∉ A) := by
  simp [xorSet]

lemma xor_comm (A B : Finset α) : xorSet A B = xorSet B A := by
  ext x
  simp [or_comm]

@[simp] lemma xor_self (A : Finset α) : xorSet A A = ∅ := by
  ext x; simp

@[simp] lemma xor_empty (A : Finset α) : xorSet A ∅ = A := by
  ext x; simp

@[simp] lemma xor_invol (A T : Finset α) : xorSet (xorSet A T) T = A := by
  ext x
  by_cases hA : x ∈ A <;> by_cases hT : x ∈ T <;> simp [hA,hT]

lemma xor_eq_empty (A B : Finset α) : xorSet A B = ∅ ↔ A = B := by
  constructor
  · intro h
    have hv := xor_invol A B
    rw [h, xor_comm ∅ B, xor_empty] at hv
    exact hv.symm
  · rintro rfl
    exact xor_self _

def flip (T : Finset α) : Finset α ≃ Finset α where
  toFun X := xorSet X T
  invFun X := xorSet X T
  left_inv X := xor_invol X T
  right_inv X := xor_invol X T

@[simp] lemma flip_apply (T X : Finset α) : flip T X = xorSet X T := rfl

def chi (T X : Finset α) : ℚ :=
  ∏ i : α, if i ∈ T ∧ i ∈ X then -1 else 1

lemma chi_comm (T X : Finset α) : chi T X = chi X T := by
  unfold chi
  apply Finset.prod_congr rfl
  intro i _
  simp [and_comm]

@[simp] lemma chi_empty (T : Finset α) : chi T ∅ = 1 := by
  simp [chi]

@[simp] lemma chi_empty_left (T : Finset α) : chi ∅ T = 1 := by
  rw [chi_comm, chi_empty]

lemma chi_xor (T X Y : Finset α) :
    chi T (xorSet X Y) = chi T X * chi T Y := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases ht : i ∈ T <;> by_cases hx : i ∈ X <;>
    by_cases hy : i ∈ Y <;> simp [ht,hx,hy]

lemma chi_xor_left (X Y T : Finset α) :
    chi (xorSet X Y) T = chi X T * chi Y T := by
  calc
    chi (xorSet X Y) T = chi T (xorSet X Y) := chi_comm _ _
    _ = chi T X * chi T Y := chi_xor _ _ _
    _ = chi X T * chi Y T := by rw [chi_comm T X, chi_comm T Y]

lemma chi_sq (T X : Finset α) : chi T X * chi T X = 1 := by
  rw [← chi_xor, xor_self, chi_empty]

lemma chi_ne_zero (T X : Finset α) : chi T X ≠ 0 := by
  intro h
  have hv := chi_sq T X
  rw [h, zero_mul] at hv
  norm_num at hv

lemma chi_singleton (T : Finset α) (i : α) :
    chi T {i} = if i ∈ T then -1 else 1 := by
  unfold chi
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

lemma chi_toggle (T X : Finset α) (i : α) (hi : i ∈ T) :
    chi T (xorSet X {i}) = -chi T X := by
  rw [chi_xor, chi_singleton, ite_eq_left hi]
  ring

def cubeN (α : Type*) [Fintype α] : ℚ :=
  Fintype.card (Finset α)

lemma cubeN_pos : 0 < cubeN α := by
  unfold cubeN
  have h : 0 < Fintype.card (Finset α) := Fintype.card_pos_iff.mpr ⟨∅⟩
  exact_mod_cast h

lemma sum_chi (T : Finset α) :
    (∑ X : Finset α, chi T X) = if T = ∅ then cubeN α else 0 := by
  classical
  by_cases hT : T = ∅
  · subst T
    simp [cubeN]
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hT
    have hv :
        (∑ X : Finset α, chi T (xorSet X {i})) =
        ∑ X : Finset α, chi T X := by
      exact (flip ({i} : Finset α)).sum_comp (fun X => chi T X)
    simp_rw [chi_toggle T _ i hi, Finset.sum_neg_distrib] at hv
    rw [ite_eq_right hT]
    linarith

lemma orth (S T : Finset α) :
    (∑ X : Finset α, chi S X * chi T X) =
      if S = T then cubeN α else 0 := by
  simp_rw [← chi_xor_left]
  simp only [sum_chi, xor_eq_empty]

def wt (f : Finset α → ℚ) (T : Finset α) : ℚ :=
  ∑ X : Finset α, chi T X * f X

lemma wt_swap (f g : Finset α → ℚ) :
    (∑ T : Finset α, wt f T * g T) =
      ∑ X : Finset α, f X * wt g X := by
  classical
  unfold wt
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro X _
  apply Finset.sum_congr rfl
  intro T _
  rw [chi_comm T X]
  ring

lemma wt_twice (f : Finset α → ℚ) (X : Finset α) :
    wt (wt f) X = cubeN α * f X := by
  classical
  unfold wt
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    (∑ x : Finset α, ∑ t : Finset α, chi X t * (chi t x * f x))
      = ∑ x : Finset α, (∑ t : Finset α, chi X t * chi x t) * f x := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro t _
          rw [chi_comm t x]
          ring
    _ = cubeN α * f X := by
      simp_rw [orth]
      rw [Finset.sum_eq_single X]
      · simp
      · intro y _ h
        rw [ite_eq_right (Ne.symm h), zero_mul]
      · simp

lemma parseval (f : Finset α → ℚ) :
    (∑ T : Finset α, (wt f T)^2) =
      cubeN α * ∑ X : Finset α, (f X)^2 := by
  calc
    (∑ T : Finset α, (wt f T)^2) = ∑ T : Finset α, wt f T * wt f T := by
      simp_rw [pow_two]
    _ = ∑ X : Finset α, f X * wt (wt f) X := wt_swap f (wt f)
    _ = cubeN α * ∑ X : Finset α, (f X)^2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro X _
      rw [wt_twice]
      ring

/-- An unnormalized Walsh multiplier. -/
def K (h : Finset α → ℚ) (X Y : Finset α) : ℚ :=
  wt h (xorSet X Y)

lemma K_symm (h : Finset α → ℚ) (X Y : Finset α) : K h X Y = K h Y X := by
  rw [K, K, xor_comm]

lemma K_action (h v : Finset α → ℚ) (X : Finset α) :
    (∑ Y : Finset α, K h X Y * v Y) =
      wt (fun T => h T * wt v T) X := by
  classical
  unfold K wt
  simp_rw [chi_xor_left, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  apply Finset.sum_congr rfl
  intro Y _
  rw [chi_comm Y T]
  ring

lemma K_eigen (h v : Finset α → ℚ) (ev : ℚ)
    (hf : ∀ T, h T * wt v T = ev * wt v T) (X : Finset α) :
    (∑ Y : Finset α, K h X Y * v Y) = (cubeN α * ev) * v X := by
  rw [K_action]
  have he : (fun T => h T * wt v T) = (fun T => ev * wt v T) := funext hf
  rw [he]
  calc
    wt (fun T => ev * wt v T) X = ev * wt (wt v) X := by
      unfold wt
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T _
      ring
    _ = (cubeN α * ev) * v X := by rw [wt_twice]; ring

def p (A X : Finset α) : ℚ := if X ⊆ A then 1 else 0
def q (A X : Finset α) : ℚ := chi Finset.univ X * p A X

lemma xor_singleton_subset_of_subset {A X : Finset α} {i : α}
    (hi : i ∈ A) (hX : X ⊆ A) : xorSet X {i} ⊆ A := by
  intro x hx
  rcases mem_xorSet.mp hx with h | h
  · exact hX h.1
  · have hxi : x = i := Finset.mem_singleton.mp h.1
    simpa [hxi] using hi

lemma xor_singleton_subset_iff {A X : Finset α} {i : α} (hi : i ∈ A) :
    xorSet X {i} ⊆ A ↔ X ⊆ A := by
  constructor
  · intro h
    have hv := xor_singleton_subset_of_subset hi h
    rwa [xor_invol] at hv
  · exact xor_singleton_subset_of_subset hi

lemma wt_p_zero {A T : Finset α} {i : α} (hiA : i ∈ A) (hiT : i ∈ T) :
    wt (p A) T = 0 := by
  classical
  have hsum :
      (∑ X : Finset α, chi T (xorSet X {i}) * p A (xorSet X {i})) =
      ∑ X : Finset α, chi T X * p A X :=
    (flip ({i} : Finset α)).sum_comp (fun X => chi T X * p A X)
  have hp (X : Finset α) : p A (xorSet X {i}) = p A X := by
    unfold p
    simp only [xor_singleton_subset_iff hiA]
  simp_rw [hp, chi_toggle T _ i hiT, neg_mul, Finset.sum_neg_distrib] at hsum
  unfold wt
  linarith

lemma wt_q (A T : Finset α) :
    wt (q A) T = wt (p A) (xorSet T Finset.univ) := by
  unfold wt q
  simp_rw [chi_xor_left, mul_assoc]

lemma wt_q_zero {A T : Finset α} (h : ¬ A ⊆ T) :
    wt (q A) T = 0 := by
  classical
  have hex : ∃ i ∈ A, i ∉ T := by
    by_contra hno
    apply h
    intro i hi
    by_contra hit
    exact hno ⟨i,hi,hit⟩
  obtain ⟨i,hi,ht⟩ := hex
  rw [wt_q]
  apply wt_p_zero hi
  simp [ht]

end Walsh
end BorgCross
