module
public import FYMoments
public import FYFourier
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section
namespace FYGeneric
open Finset
open scoped BigOperators Classical

variable {K : Type*} [Field K] [Fintype K] {n k : ℕ}

theorem card_indices (k : ℕ) : Fintype.card (I k) = 2*k := by
  simp [I, two_mul]

def slopes (k : ℕ) (b : I k → K) : I k → K := fun i => signs K k i * b i
theorem slopes_separate (b : I k → K)
    (hb : ¬ ∃ t : K, ∀ i, b i = t * signs K k i) :
    ∀ j, ∃ i, slopes k b i ≠ slopes k b j := by
  intro j
  by_contra! h
  apply hb
  refine ⟨slopes k b j, ?_⟩
  intro i
  rw [← h i]
  cases i <;> simp [slopes, signs]

theorem coeff_slope_norm (A : Finset (V K n)) (b : I k → K) (u v : V K n) (i : I k) :
    ‖coeff A (signs K k i • u + b i • v)‖ = ‖coeff A (u + slopes k b i • v)‖ := by
  cases i with
  | inl i => simp [signs, slopes]
  | inr i =>
    simp only [signs, slopes, Sum.elim_inr, neg_one_smul, neg_one_mul, neg_smul, one_smul]
    rw [show -u + b (.inr i) • v = -(u + -(b (.inr i) • v)) by abel,
      coeff_neg]
    simp

theorem energy_lower (A : Finset (V K n)) (k : ℕ) :
    (A.card : ℝ)^(2*k) / (Fintype.card (V K n) : ℝ) ≤ oneCount A (signs K k) := by
  rw [energy_eq]
  unfold avgR
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h := Finset.single_le_sum (s:= (univ : Finset (V K n)))
    (f:=fun u => ‖coeff A u‖^(2*k)) (fun u _ => pow_nonneg (norm_nonneg _) _) (mem_univ 0)
  simpa [coeff_zero, Complex.norm_natCast] using h

/-- Uniform bound for solutions obeying a fixed additional independent equation.
The exponent uses ordinary natural powers throughout. -/
theorem rank_two_energy (A : Finset (V K n)) (hA : 0 < A.card)
    (hk : 2 ≤ k) (b : I k → K) (hb : ¬ ∃ t : K, ∀ i, b i=t * signs K k i)
    (r : ℝ) (hr : 1 ≤ r) :
    twoCount A (signs K k) b ≤ (A.card:ℝ)^k * ((2*k:ℕ):ℝ) *
      (r^(2*k-3) + oneCount A (signs K k) / (A.card:ℝ)^k / r) := by
  classical
  let t := Real.sqrt (A.card:ℝ)
  let g : V K n → ℝ := fun u => ‖coeff A u‖ / t
  have ha : 0 < (A.card:ℝ) := by exact_mod_cast hA
  have ht : 0 < t := Real.sqrt_pos.mpr ha
  have ht2 : t^2=(A.card:ℝ) := Real.sq_sqrt ha.le
  have htk : t^(2*k) = (A.card:ℝ)^k := by rw [pow_mul, ht2]
  have hg (u : V K n) : 0 ≤ g u := div_nonneg (norm_nonneg _) ht.le
  have hs : avgR (fun u => g u^2)=1 := by
    change avgR (fun u => (‖coeff A u‖ / t)^2)=1
    simp_rw [div_pow]
    rw [avgR_div, ht2, parseval_A, div_self ha.ne']
  have hb' : avgR (fun u => g u^(2*k)) = oneCount A (signs K k) / (A.card:ℝ)^k := by
    change avgR (fun u => (‖coeff A u‖ / t)^(2*k))=_
    simp_rw [div_pow]
    rw [avgR_div, htk, energy_eq]
  have hprod (u v : V K n) :
      (∏ i : I k, ‖coeff A (signs K k i • u + b i • v)‖) =
       (A.card : ℝ)^k * ∏ i : I k, g (u+slopes k b i•v) := by
    calc
      _ = ∏ i : I k, t * g (u + slopes k b i•v) := by
        apply Finset.prod_congr rfl
        intro i _
        rw [coeff_slope_norm]
        dsimp [g]
        field_simp [ht.ne']
      _ = _ := by simp [Finset.prod_mul_distrib, ← two_mul, htk]
  have hlow : 3 ≤ Fintype.card (I k) := by rw [card_indices]; omega
  have htwo := slopeProduct_le (slopes k b) (slopes_separate b hb) hlow g hg hs r hr
  rw [card_indices, hb'] at htwo
  calc
    _ ≤ _ := count_two_norm_le A (signs K k) b
    _ = (A.card:ℝ)^k * avgR (fun u => avgR (fun v =>
          ∏ i : I k, g (u + slopes k b i • v))) := by simp_rw [hprod, avgR_mul_left]
    _ ≤ _ := by simpa [mul_assoc] using mul_le_mul_of_nonneg_left htwo
                    (pow_nonneg ha.le k)

end FYGeneric
