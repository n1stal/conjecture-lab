module
public import FYEnergy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
namespace FYGeneric
open Finset
open scoped BigOperators Classical

variable {K : Type*} [Field K] [Fintype K] {n k : ℕ}

def genericCount {J : Type*} [Fintype J] (A : Finset (V K n)) (a : J → K) : ℝ :=
  ∑ x : J → A, if Generic a (fun i => (x i).val) then 1 else 0

def extra {J : Type*} [Fintype J] (a : J → K) : Finset (J → K) :=
  univ.filter fun b => ¬ ∃ t : K, ∀ i, b i = t * a i

theorem union_count {J : Type*} [Fintype J] (A : Finset (V K n)) (a : J → K) :
    oneCount A a ≤ genericCount A a + ∑ b ∈ extra a, twoCount A a b := by
  classical
  let v (x : J → A) := fun i => (x i).val
  let good (x : J → A) : ℝ := if Generic a (v x) then 1 else 0
  let both (x : J → A) (b : J → K) : ℝ :=
    if lin a (v x)=0 ∧ lin b (v x)=0 then 1 else 0
  have hn x b : 0 ≤ both x b := by dsimp [both]; split <;> norm_num
  have hh (x : J → A) :
      (if lin a (v x)=0 then (1:ℝ) else 0) ≤ good x + ∑ b ∈ extra a, both x b := by
    have hsum : 0 ≤ ∑ b ∈ extra a, both x b := Finset.sum_nonneg fun b _ => hn x b
    by_cases hlin : lin a (v x)=0
    · by_cases hg : Generic a (v x)
      · simp [good, hg, hlin, hsum]
      · have hall : ¬ ∀ b : J → K, lin b (v x) = 0 → ∃ t : K, ∀ i, b i=t*a i :=
          fun h => hg ⟨hlin, h⟩
        obtain ⟨b,hb⟩ := not_forall.mp hall
        obtain ⟨hb0,hb1⟩ := not_imp.mp hb
        have hmem : b ∈ extra a := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb1⟩
        have h1 := Finset.single_le_sum (s:=extra a) (f:=both x) (fun c _ => hn x c) hmem
        simpa [good, both, hlin, hb0, hg] using h1
    · have hgood : 0 ≤ good x := by dsimp [good]; split <;> norm_num
      simpa [hlin] using add_nonneg hgood hsum
  calc
    _ ≤ ∑ x : J → A, (good x + ∑ b ∈ extra a, both x b) :=
      Finset.sum_le_sum fun x _ => hh x
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_comm (s:=univ) (t:=extra a)]
      rfl

/-- Above a constant times |V|^(1/k), at least half the additive energy consists
of F_q-linearly generic solutions of the EXACT equal-k-sums equation. The constant
is independent of the dimension. The powered threshold is equivalent to the usual
root formulation; an explicit unpowered corollary appears below. -/
theorem generic_supersaturation (K : Type*) [Field K] [Fintype K] (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (A : Finset (V K n)),
      C*(Fintype.card (V K n):ℝ) ≤ (A.card:ℝ)^k →
      oneCount A (signs K k) / 2 ≤ genericCount A (signs K k) := by
  classical
  let m := 2*k
  let Bc : ℝ := Fintype.card (I k → K)
  let r : ℝ := 4 * Bc * m
  have hm : 4 ≤ m := by dsimp [m]; omega
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have hc : (1:ℝ) ≤ Bc := by
    dsimp [Bc]; exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Fintype.card_ne_zero (α:=(I k → K))))
  have hr : 1 ≤ r := by
    have hml : (1:ℝ) ≤ m := by exact_mod_cast (show 1≤m by omega)
    dsimp [r]; nlinarith [mul_le_mul hc hml zero_le_one (by linarith : 0 ≤ Bc)]
  have hrp : 0 < r := by linarith
  refine ⟨r^(m-2), pow_pos hrp _, ?_⟩
  intro n A hlarge
  let P : ℝ := (A.card:ℝ)^k
  let E := oneCount A (signs K k)
  let N : ℝ := Fintype.card (V K n)
  have hN : 0<N := by dsimp [N]; exact_mod_cast (Fintype.card_pos (α:=V K n))
  have hp : 0<P := (mul_pos (pow_pos hrp _) hN).trans_le hlarge
  have ha : 0 < A.card := by
    by_contra! h
    have h0 : A.card=0 := by omega
    simpa [P, h0, zero_pow (show k≠0 by omega)] using hp
  have hEc : P^2 ≤ E*N := by
    have h := (div_le_iff₀ hN).mp (energy_lower A k)
    simpa [P, E, N, ← pow_mul, Nat.mul_comm k 2] using h
  have hB : r^(m-2) ≤ E/P := by
    apply (le_div_iff₀ hp).mpr
    apply (mul_le_mul_iff_left₀ hN).mp
    calc
      _ = (r^(m-2)*N)*P := by ring
      _ ≤ P*P := mul_le_mul_of_nonneg_right hlarge hp.le
      _ ≤ E*N := by nlinarith only [hEc]
  have hpow : r^(m-3)*r = r^(m-2) := by
    rw [← pow_succ]; congr 1; omega
  have hsmall : r^(m-3) ≤ (E/P)/r := (le_div_iff₀ hrp).mpr (hpow.trans_le hB)
  have hconst : Bc * (P*(m:ℝ)*((E/P)/r + (E/P)/r)) = E/2 := by
    dsimp [r]
    field_simp [hp.ne', (show Bc≠0 by linarith), hm0.ne'] <;> ring
  let a := signs K k
  let U := P*(m:ℝ)*(r^(m-3)+(E/P)/r)
  have hE0 : 0 ≤ E := by dsimp [E, oneCount]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hsum : (∑ b ∈ extra a, twoCount A a b) ≤ E/2 := by
    calc
      _ ≤ ∑ _b ∈ extra a, U := by
        apply Finset.sum_le_sum
        intro b hb
        have hb' : ¬ ∃ t : K, ∀ i, b i = t*a i := (Finset.mem_filter.mp hb).2
        exact rank_two_energy A ha hk b hb' r hr
      _ = ((extra a).card:ℝ)*U := by simp [nsmul_eq_mul]
      _ ≤ Bc*U := mul_le_mul_of_nonneg_right (by
        dsimp [Bc]; exact_mod_cast (Finset.card_le_univ (extra a))) hU
      _ ≤ Bc * (P*(m:ℝ)*((E/P)/r + (E/P)/r)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        exact mul_le_mul_of_nonneg_left (add_le_add hsmall (le_refl _)) (mul_nonneg hp.le hm0.le)
      _ = E/2 := hconst
  have hu := union_count A a
  change E ≤ genericCount A a + _ at hu
  change E/2 ≤ genericCount A a
  linarith

theorem generic_solution_powered (K : Type*) [Field K] [Fintype K] (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (A : Finset (V K n)),
      C*(Fintype.card (V K n):ℝ) ≤ (A.card:ℝ)^k →
      ∃ x : I k → A, Generic (signs K k) (fun i => (x i).val) := by
  classical
  obtain ⟨C,hC,h⟩ := generic_supersaturation K k hk
  refine ⟨C,hC,?_⟩
  intro n A hA
  have hN : 0<(Fintype.card (V K n):ℝ) := by exact_mod_cast (Fintype.card_pos (α:=V K n))
  have ha : 0 < (A.card:ℝ)^k := (mul_pos hC hN).trans_le hA
  have hpos : 0 < oneCount A (signs K k) := by
    apply lt_of_lt_of_le _ (energy_lower A k)
    apply div_pos _ hN
    rw [Nat.mul_comm 2 k, pow_mul]; positivity
  have hg := h n A hA
  by_contra! hall
  have hz : genericCount A (signs K k)=0 := by simp [genericCount, hall]
  linarith

/-- The affirmative answer to Frederickson--Yepremyan, Question 8.1. -/
theorem question_eight_one (K : Type*) [Field K] [Fintype K] (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (A : Finset (V K n)),
      C*(Fintype.card (V K n):ℝ)^((k:ℝ)⁻¹) ≤ (A.card:ℝ) →
      ∃ x : I k → A, Generic (signs K k) (fun i => (x i).val) := by
  obtain ⟨D,hD,h⟩ := generic_solution_powered K k hk
  have hk0 : k≠0 := by omega
  have hkr : (k:ℝ) ≠ 0 := by exact_mod_cast hk0
  refine ⟨D^((k:ℝ)⁻¹), Real.rpow_pos_of_pos hD _, ?_⟩
  intro n A hA
  apply h n A
  have hn : 0 ≤ (Fintype.card (V K n):ℝ) := Nat.cast_nonneg _
  have hp := pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg hD.le _) (Real.rpow_nonneg hn _)) hA k
  rw [mul_pow] at hp
  have root (x:ℝ) (hx:0≤x) : (x^((k:ℝ)⁻¹))^k=x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    simp [hkr]
  simpa only [root D hD.le, root _ hn] using hp

end FYGeneric
