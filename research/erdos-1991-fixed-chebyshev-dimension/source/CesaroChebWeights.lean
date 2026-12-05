module
public import CesaroChebFormula

@[expose] public section
noncomputable section
set_option maxHeartbeats 400000
namespace Erdos1991Cesaro
open Polynomial Finset Real
open scoped BigOperators Classical

/-- Elementary half-chord comparison on the full interpolation angle interval. -/
theorem sin_le_two_sin_mean {theta psi : ℝ}
    (ht0 : 0 ≤ theta) (ht1 : theta ≤ Real.pi)
    (hp0 : 0 ≤ psi) (hp1 : psi ≤ Real.pi) :
    Real.sin psi ≤ 2*Real.sin ((theta+psi)/2) := by
  have hs0 : 0 ≤ Real.sin (psi/2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hc0 : 0 ≤ Real.cos (psi/2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith⟩
  have hid : Real.sin psi = 2*Real.sin (psi/2)*Real.cos (psi/2) := by
    rw [← Real.sin_two_mul]
    congr 1
    ring
  by_cases hm : (theta+psi)/2 ≤ Real.pi/2
  · have hsin : Real.sin (psi/2) ≤ Real.sin ((theta+psi)/2) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hm (by linarith)
    rw [hid]
    nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one (psi/2)) hs0]
  · have hsin : Real.cos (psi/2) ≤ Real.sin ((theta+psi)/2) := by
      rw [← Real.sin_pi_div_two_sub,← Real.sin_pi_sub ((theta+psi)/2)]
      apply Real.sin_le_sin_of_le_of_le_pi_div_two <;> linarith [Real.pi_pos]
    rw [hid]
    nlinarith [mul_le_mul_of_nonneg_right (Real.sin_le_one (psi/2)) hc0]

theorem cheb_chord_lower {theta psi : ℝ}
    (ht0 : 0 ≤ theta) (ht1 : theta ≤ Real.pi)
    (hp0 : 0 ≤ psi) (hp1 : psi ≤ Real.pi) :
    Real.sin psi * |theta-psi| / Real.pi ≤ |Real.cos theta-Real.cos psi| := by
  have hm0 : 0 ≤ Real.sin ((theta+psi)/2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have ha : |(theta-psi)/2| ≤ Real.pi/2 := by
    rw [abs_div]
    norm_num
    apply (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)).mpr
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hd := Real.mul_abs_le_abs_sin ha
  have hd' : |theta-psi| /Real.pi ≤ |Real.sin ((theta-psi)/2)| := by
    have he : 2/Real.pi* |(theta-psi)/2| = |theta-psi| /Real.pi := by
      rw [abs_div]
      norm_num
    rwa [he] at hd
  have hmul := mul_le_mul (sin_le_two_sin_mean ht0 ht1 hp0 hp1) hd'
    (div_nonneg (abs_nonneg _) Real.pi_pos.le) (by positivity)
  calc
    _ = Real.sin psi * (|theta-psi| /Real.pi) := by ring
    _ ≤ (2*Real.sin ((theta+psi)/2))* |Real.sin ((theta-psi)/2)| := hmul
    _ = _ := by rw [Real.cos_sub_cos,abs_mul,abs_mul,abs_of_nonneg hm0]; norm_num

theorem cheb_weight_angle {n : ℕ} (i : Fin n) {theta : ℝ}
    (ht0 : 0 ≤ theta) (ht1 : theta ≤ Real.pi) (hne : theta ≠ chebAngle i) :
    |(cardPoly (chebRow n) i).eval (Real.cos theta)| ≤
      Real.pi* |Real.cos ((n:ℝ)*theta)| / ((n:ℝ)* |theta-chebAngle i|) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0<n from Nat.zero_lt_of_lt i.isLt)
  have hdist : 0 < |theta-chebAngle i| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hcne : Real.cos theta ≠ node (chebRow n) i := by
    rw [chebRow_node]
    intro h
    exact hne (Real.injOn_cos ⟨ht0,ht1⟩
      ⟨(chebAngle_pos i).le,(chebAngle_lt_pi i).le⟩ h)
  rw [cheb_cardinal_abs_formula i theta hcne]
  have hch : Real.sin (chebAngle i)* |theta-chebAngle i| /Real.pi ≤
       |Real.cos theta-Real.cos (chebAngle i)| :=
    cheb_chord_lower ht0 ht1 (chebAngle_pos i).le (chebAngle_lt_pi i).le
  have hch' := (div_le_iff₀ Real.pi_pos).mp hch
  have hcp : 0 < |Real.cos theta-Real.cos (chebAngle i)| := by
    apply abs_pos.mpr
    rw [sub_ne_zero,←chebRow_node]
    exact hcne
  apply (div_le_div_iff₀ (mul_pos hn hcp) (mul_pos hn hdist)).2
  have hmul := mul_le_mul_of_nonneg_left hch'
    (show 0 ≤ (n:ℝ)* |Real.cos ((n:ℝ)*theta)| by positivity)
  nlinarith

theorem cheb_weight_bound {n : ℕ} (i : Fin n) {theta : ℝ}
    (ht0 : 0 ≤ theta) (ht1 : theta ≤ Real.pi) :
    |(cardPoly (chebRow n) i).eval (Real.cos theta)| ≤ Real.pi := by
  by_cases h : theta = chebAngle i
  · rw [h,←chebRow_node]
    unfold cardPoly
    rw [Lagrange.eval_basis_self (node_inj _).injOn (Finset.mem_univ i),abs_one]
    linarith [Real.two_le_pi]
  · refine (cheb_weight_angle i ht0 ht1 h).trans ?_
    have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0<n from Nat.zero_lt_of_lt i.isLt)
    have hd : 0 < |theta-chebAngle i| := abs_pos.mpr (sub_ne_zero.mpr h)
    apply (div_le_iff₀ (mul_pos hn hd)).2
    have he := Real.abs_cos_sub_cos_le ((n:ℝ)*theta) ((n:ℝ)*chebAngle i)
    rw [chebAngle_cos_zero,sub_zero,← mul_sub,abs_mul,abs_of_pos hn] at he
    nlinarith [mul_le_mul_of_nonneg_left he Real.pi_pos.le]

theorem cheb_weight_far {n k : ℕ} (i : Fin n) {theta : ℝ}
    (ht0 : 0 ≤ theta) (ht1 : theta ≤ Real.pi) (hk : 0 < k)
    (hfar : Real.pi*(k:ℝ)/(n:ℝ) ≤ |theta-chebAngle i|) :
    |(cardPoly (chebRow n) i).eval (Real.cos theta)| ≤ 1/(k:ℝ) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0<n from Nat.zero_lt_of_lt i.isLt)
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hk
  have hd : 0 < |theta-chebAngle i| := (by positivity : 0<Real.pi*(k:ℝ)/(n:ℝ)).trans_le hfar
  have hne : theta ≠ chebAngle i := fun e => by simp [e] at hd
  have hw := cheb_weight_angle i ht0 ht1 hne
  refine hw.trans ?_
  apply (div_le_div_iff₀ (mul_pos hn hd) hkR).2
  have hq := Real.abs_cos_le_one ((n:ℝ)*theta)
  have hh := (div_le_iff₀ hn).mp hfar
  nlinarith [mul_le_mul_of_nonneg_left hq (show 0≤Real.pi*(k:ℝ) by positivity)]

/-- The cruder physical-distance bound useful for separating two target windows. -/
theorem cheb_weight_physical {n : ℕ} (i : Fin n) {theta delta : ℝ}
    (hd : 0 < delta) (hfar : delta ≤ |Real.cos theta-node (chebRow n) i|) :
    |(cardPoly (chebRow n) i).eval (Real.cos theta)| ≤ 1/((n:ℝ)*delta) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0<n from Nat.zero_lt_of_lt i.isLt)
  have hne : Real.cos theta ≠ node (chebRow n) i := by
    intro h
    rw [h,sub_self,abs_zero] at hfar
    linarith
  rw [cheb_cardinal_abs_formula i theta hne]
  rw [←chebRow_node]
  apply (div_le_div_iff₀ (mul_pos hn (hd.trans_le hfar)) (mul_pos hn hd)).2
  have hs : 0 ≤ Real.sin (chebAngle i) := (chebAngle_sin_pos i).le
  have hnum : |Real.cos ((n:ℝ)*theta)| *Real.sin (chebAngle i) ≤ 1 := by
    exact (mul_le_mul (Real.abs_cos_le_one _) (Real.sin_le_one _) hs (by norm_num)).trans_eq (one_mul _)
  nlinarith [mul_le_mul_of_nonneg_right hnum (show 0≤(n:ℝ)*delta by positivity),
    mul_le_mul_of_nonneg_left hfar hn.le]

#print axioms cheb_weight_bound
#print axioms cheb_weight_physical
end Erdos1991Cesaro
