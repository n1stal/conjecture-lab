module

public import FRCritical.FRDownset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace FalgasRavry
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]

noncomputable def riseTop (F : Family α) (A : Finset α) :=
  tracked F Finset.univ.toList A

noncomputable def mirror (F : Family α) (A : Finset α) : Finset α := (riseTop F A)ᶜ

lemma mirror_inj {F : Family α} (hF : UnionClosed F) :
    Set.InjOn (mirror F) (↑F : Set (Finset α)) := by
  intro A hA B hB he
  exact tracked_injOn hF _ hA hB (compl_injective he)

lemma mirror_down (F : Family α) : IsLower (F.image (mirror F)) := by
  intro X hX Y hYX
  obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hX
  have hsubset : riseTop F A ⊆ Yᶜ := by simpa [mirror] using compl_le_compl hYX
  obtain ⟨B,hB,h⟩ := Finset.mem_image.mp (uppercase F _ (original_into _ hA) _ hsubset)
  refine Finset.mem_image.mpr ⟨B,hB,?_⟩
  change (tracked F Finset.univ.toList B)ᶜ = Y
  rw [h,compl_compl]

lemma mirror_budget {F R : Family α} (hF : UnionClosed F) (hR : R ⊆ F) :
    2 * ((∑ A ∈ R, (mirror F A).card : ℕ) : ℝ) * Real.log 2 ≤ nlog F.card := by
  have hd := down_total (F.image (mirror F)) (mirror_down F)
  rw [Finset.card_image_of_injOn (mirror_inj hF)] at hd
  have hsum : total (F.image (mirror F)) = ∑ A ∈ F, (mirror F A).card := by
    unfold total
    exact Finset.sum_image (fun _ ha _ hb h => mirror_inj hF ha hb h)
  rw [hsum] at hd
  have hm : (∑ A ∈ R, (mirror F A).card) ≤ ∑ A ∈ F, (mirror F A).card :=
    Finset.sum_le_sum_of_subset_of_nonneg hR (by intros; exact Nat.zero_le _)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hm)
    (by norm_num)) (Real.log_nonneg (by norm_num))).trans hd

/-- Kraft for fair Boolean cubes, with logarithms. The chosen original rows
need not be closed under anything. -/
lemma log_packing {ι : Type*} (R : Finset ι) (u : ι → ℕ) (n : ℕ)
    (h : (∑ A ∈ R, 2^(u A) : ℕ) ≤ 2^n) :
    nlog R.card + ((∑ A ∈ R, u A : ℕ) : ℝ) * Real.log 2 ≤
      (R.card:ℝ) * n * Real.log 2 := by
  classical
  by_cases rz : R.card = 0
  · have : R=∅ := Finset.card_eq_zero.mp rz
    simp [this,nlog]
  have r0 : 0 < (R.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero rz
  have hpack : ∑ A ∈ R, (2:ℝ)^u A ≤ (2:ℝ)^n := by exact_mod_cast h
  let a : ℝ := (R.card:ℝ) / (2:ℝ)^n
  have ha : 0 < a := div_pos r0 (by positivity)
  have hx : ∑ A ∈ R, a*(2:ℝ)^u A ≤ (R.card:ℝ) := by
    rw [← Finset.mul_sum]
    calc
      _ ≤ a*(2:ℝ)^n := mul_le_mul_of_nonneg_left hpack ha.le
      _ = _ := div_mul_cancel₀ _ (by positivity)
  have ht : ∀ A ∈ R, Real.log a + (u A:ℝ)*Real.log 2 ≤ a*(2:ℝ)^u A - 1 := by
    intro A _
    rw [← Real.log_pow, ← Real.log_mul ha.ne' (by positivity)]
    exact Real.log_le_sub_one_of_pos (by positivity)
  have hs := Finset.sum_le_sum ht
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul] at hs
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hs
  have hz : Real.log a = Real.log (R.card:ℝ) - (n:ℝ)*Real.log 2 := by
    rw [show a = _ / _ from rfl, Real.log_div r0.ne' (by positivity), Real.log_pow]
  rw [hz] at hs
  push_cast
  unfold nlog
  linarith

theorem trimmed_reimer {F R : Family α} (hF : UnionClosed F) (hR : R ⊆ F) :
    2*(nlog R.card - (total R:ℝ)*Real.log 2) ≤ nlog F.card := by
  let u := fun A : Finset α => (riseTop F A).card - A.card
  have ht := log_packing R u (Fintype.card α) (packing_count hF hR _)
  have hrow (A : Finset α) : u A + (mirror F A).card + A.card = Fintype.card α := by
    have e := Finset.card_le_card (tracked_extends F Finset.univ.toList A)
    change A.card ≤ (riseTop F A).card at e
    have q := Finset.card_le_univ (riseTop F A)
    simp only [u, mirror,Finset.card_compl]
    omega
  have hsum : (∑ A ∈ R, u A) + (∑ A ∈ R, (mirror F A).card) + total R =
      R.card * Fintype.card α := by
    unfold total
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    simp [hrow]
  have ht' : ((∑ A ∈ R, u A : ℕ):ℝ) + ((∑ A ∈ R, (mirror F A).card : ℕ):ℝ) +
     (total R:ℝ) = (R.card:ℝ)*(Fintype.card α:ℝ) := by exact_mod_cast hsum
  have hm := mirror_budget hF hR
  nlinarith only [ht,hm,congrArg (fun x : ℝ => x*Real.log 2) ht']

lemma nlog_tangent {m r : ℝ} (hm : 0<m) (hr : 0≤r) :
    nlog m - (m-r)*(Real.log m+1) ≤ nlog r := by
  rcases eq_or_lt_of_le hr with rfl | h
  · simp [nlog]
    linarith
  have ht := Real.log_le_sub_one_of_pos (div_pos hm h)
  rw [Real.log_div hm.ne' h.ne'] at ht
  have hs := mul_le_mul_of_nonneg_right ht h.le
  simp only [sub_mul,div_mul_cancel₀ _ h.ne',one_mul] at hs
  unfold nlog
  linarith


noncomputable def logTwo (x : ℝ) := Real.log x / Real.log 2

theorem trim_affine {F R : Family α} (hF : UnionClosed F) (hR : R ⊆ F)
    (hm : 0<F.card) :
    (F.card:ℝ)*(logTwo F.card/2) - ((F.card:ℝ) - R.card)*(logTwo F.card + 1 / Real.log 2)
      ≤ (total R:ℝ) := by
  have u := trimmed_reimer hF hR
  have v := nlog_tangent (m := (F.card:ℝ)) (r := (R.card:ℝ)) (by exact_mod_cast hm) (by positivity)
  unfold nlog at u v
  have h2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  apply (mul_le_mul_iff_of_pos_right h2).mp
  unfold logTwo
  have hid (m r : ℝ) : (m*(Real.log m/Real.log 2/2) -
      (m-r)*(Real.log m/Real.log 2+1/Real.log 2))*Real.log 2 =
      m*Real.log m/2-(m-r)*(Real.log m+1) := by field_simp
  rw [hid]
  linarith

end FalgasRavry
