module
public import ESWeakP7AnticoncentrationCore

@[expose] public section
namespace ErdosSos1986.P7
open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

def signedSubset (s : Finset α) (w : α → ℝ) (X : Finset α) : ℝ :=
  2 * (∑ v ∈ X, w v) - ∑ v ∈ s, w v

noncomputable def smallBall (s : Finset α) (w : α → ℝ) (a : ℝ) : Finset (Finset α) :=
  s.powerset.filter fun X => |signedSubset s w X| ≤ a

private noncomputable def phase {h : ℕ} (a : ℝ) (i : Fin h) : ℝ :=
  i.val / ((h:ℝ)*a)

private lemma phase_bound {h : ℕ} (hh : 0 < h) {a : ℝ} (ha : 1 ≤ a)
    (i j : Fin h) : |phase a i-phase a j| * a ≤ 1 := by
  have hh' : (0:ℝ) < h := by exact_mod_cast hh
  have ha' : 0<a := by linarith
  have hi : (i.val:ℝ) < h := by exact_mod_cast i.isLt
  have hj : (j.val:ℝ) < h := by exact_mod_cast j.isLt
  have hdiff : |(i.val:ℝ)-j.val| ≤ h := abs_le.mpr ⟨by linarith [Nat.cast_nonneg i.val (α:=ℝ)],
      by linarith [Nat.cast_nonneg j.val (α:=ℝ)]⟩
  calc
    _ = |(i.val:ℝ)-j.val| / (h:ℝ) := by
      unfold phase
      rw [← sub_div, abs_div, abs_of_pos (mul_pos hh' ha')]
      field_simp
    _ ≤ 1 := (div_le_one hh').mpr hdiff

private lemma phase_gap {h : ℕ} (hh : 0 < h) {a : ℝ} (ha : 1 ≤ a)
    {i j : Fin h} (hij : i ≠ j) : 1 ≤ (phase a i-phase a j)^2*((h:ℝ)*a)^2 := by
  have hh' : (0:ℝ)<h := by exact_mod_cast hh
  have ha' : 0<a := by linarith
  have hne : i.val ≠ j.val := fun he => hij (Fin.ext he)
  have hd : (1:ℝ) ≤ |(i.val:ℝ)-j.val| := by
    rcases lt_or_gt_of_ne hne with hn|hn
    · have hle : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (Nat.succ_le_of_lt hn)
      rw [abs_of_nonpos (by linarith : (i.val:ℝ)-j.val≤0)]
      linarith
    · have hle : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (Nat.succ_le_of_lt hn)
      rw [abs_of_nonneg (by linarith : 0≤(i.val:ℝ)-j.val)]
      linarith
  have hu : 1 ≤ |phase a i-phase a j| * ((h:ℝ)*a) := by
    unfold phase
    rw [← sub_div, abs_div, abs_of_pos (mul_pos hh' ha'), div_mul_cancel₀ _ (ne_of_gt (mul_pos hh' ha'))]
    exact hd
  calc
    1 = (1:ℝ)^2 := by norm_num
    _ ≤ (|phase a i-phase a j| * ((h:ℝ)*a))^2 := by gcongr
    _ = _ := by rw [mul_pow, sq_abs]

private noncomputable def finiteKernel (h : ℕ) (a z : ℝ) : ℝ :=
  ∑ i : Fin h, ∑ j : Fin h, Real.cos ((phase a i - phase a j)*z)

private lemma finiteKernel_nonneg (h : ℕ) (a z : ℝ) : 0 ≤ finiteKernel h a z := by
  simpa only [finiteKernel, sub_mul] using
    sum_cosine_difference_nonneg (fun i : Fin h => phase a i*z)

private lemma finiteKernel_lower {h : ℕ} (hh : 0<h) {a z : ℝ}
    (ha : 1≤a) (hz : |z|≤a) : (h:ℝ)^2/2 ≤ finiteKernel h a z := by
  calc
    _ = ∑ _i : Fin h, ∑ _j : Fin h, (1:ℝ)/2 := by simp; ring
    _ ≤ _ := by
      apply Finset.sum_le_sum; intro i _
      apply Finset.sum_le_sum; intro j _
      have ht : |(phase a i-phase a j)*z| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left hz (abs_nonneg _)).trans (phase_bound hh ha i j)
      have hh' := abs_le.mp ht
      have hsq : ((phase a i-phase a j)*z)^2 ≤ 1 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hh'.2) (by linarith : 0 ≤ 1+(phase a i-phase a j)*z)]
      linarith [Real.one_sub_sq_div_two_le_cos (x := (phase a i-phase a j)*z)]

private theorem phase_characteristic (s : Finset α) (w : α → ℝ)
    {a : ℝ} {h : ℕ} (ha : 1≤a) (hh : 0<h) (hw : ∀ v ∈ s, |w v|≤1)
    (hv : 8*(h:ℝ)^3*a^2 ≤ ∑ v ∈ s, (w v)^2) (i j : Fin h) :
    (∑ X ∈ s.powerset, Real.cos ((phase a i-phase a j)*signedSubset s w X))
      ≤ (if i=j then (2:ℝ)^s.card else 0) + (2:ℝ)^s.card/h := by
  let z := phase a i - phase a j
  have hsum : (∑ X ∈ s.powerset, Real.cos ((phase a i-phase a j)*signedSubset s w X)) =
      (2:ℝ)^s.card * ∏ v ∈ s, Real.cos (z*w v) := by
    simpa [signedSubset, z] using subset_cosine_sum s w z 0
  have hh' : (0:ℝ)<h := by exact_mod_cast hh
  by_cases hij : i=j
  · subst j
    rw [hsum]
    simp only [z, sub_self, zero_mul, Real.cos_zero, Finset.prod_const_one, mul_one, ite_true]
    exact le_add_of_nonneg_right (by positivity)
  rw [hsum, if_neg hij, zero_add]
  have hz : |z| ≤ 1 := by
    have H := phase_bound hh ha i j
    have HH := mul_le_mul_of_nonneg_left ha (abs_nonneg z)
    change |z| * a ≤ 1 at H
    simpa only [mul_one] using HH.trans H
  have HG (v) (hv' : v ∈ s) : |z*w v|≤1 := by
    rw [abs_mul]; simpa using mul_le_mul hz (hw v hv') (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
  obtain ⟨hp0,hp⟩ := cosine_product_reciprocal s (fun v => z*w v) HG
  have hsum2 : (∑ v ∈ s, (z*w v)^2) = z^2 * ∑ v ∈ s, (w v)^2 := by
    simp [Finset.mul_sum, mul_pow]
  rw [hsum2] at hp
  have hag := phase_gap hh ha hij
  change 1 ≤ z^2*((h:ℝ)*a)^2 at hag
  have hm : (h:ℝ) ≤ 1+z^2*(∑ v ∈ s, (w v)^2)/8 := by
    nlinarith [mul_le_mul_of_nonneg_left hv (sq_nonneg z),mul_le_mul_of_nonneg_right hag hh'.le]
  have hprod : (∏ v ∈ s, Real.cos (z*w v))*(h:ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hm hp0).trans hp
  apply (le_div_iff₀ hh').mpr
  rw [mul_assoc]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ (2:ℝ)^s.card)

/-- Finite small-ball estimate with no use of CLT, analytic integration or Sperner's theorem. -/
theorem weighted_sign_small_ball (s : Finset α) (w : α → ℝ)
    {a : ℝ} {h : ℕ} (ha : 1≤a) (hh : 0<h) (hw : ∀ v ∈ s, |w v|≤1)
    (hv : 8*(h:ℝ)^3*a^2 ≤ ∑ v ∈ s, (w v)^2) :
    h*(smallBall s w a).card ≤ 4*2^s.card := by
  classical
  have hh' : (0:ℝ)<h := by exact_mod_cast hh
  have low : ((smallBall s w a).card:ℝ)*((h:ℝ)^2/2) ≤
      ∑ X ∈ s.powerset, finiteKernel h a (signedSubset s w X) := by
    calc
      _ = ∑ _X ∈ smallBall s w a, (h:ℝ)^2/2 := by simp
      _ ≤ ∑ X ∈ smallBall s w a, finiteKernel h a (signedSubset s w X) :=
        Finset.sum_le_sum fun X hX => finiteKernel_lower hh ha (Finset.mem_filter.mp hX).2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun X _ _ => finiteKernel_nonneg _ _ _)
  let f := fun (X : Finset α) (i j : Fin h) =>
    Real.cos ((phase a i-phase a j)*signedSubset s w X)
  have up : (∑ X ∈ s.powerset, finiteKernel h a (signedSubset s w X)) ≤
      2*(h:ℝ)*(2:ℝ)^s.card := by
    calc
      _ = ∑ i : Fin h, ∑ X ∈ s.powerset, ∑ j : Fin h, f X i j := Finset.sum_comm
      _ = ∑ i : Fin h, ∑ j : Fin h, ∑ X ∈ s.powerset, f X i j := by
        apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
      _ ≤ ∑ i : Fin h, ∑ j : Fin h, ((if i=j then (2:ℝ)^s.card else 0) + (2:ℝ)^s.card/h) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          phase_characteristic s w ha hh hw hv i j
      _ = _ := by
        simp [Finset.sum_add_distrib]
        field_simp; ring
  have ht := low.trans up
  have hreal : (h:ℝ)*(smallBall s w a).card ≤ 4*(2:ℝ)^s.card := by
    apply le_of_mul_le_mul_right (a := (h:ℝ)) _ hh'
    nlinarith only [ht]
  exact_mod_cast hreal

end ErdosSos1986.P7
