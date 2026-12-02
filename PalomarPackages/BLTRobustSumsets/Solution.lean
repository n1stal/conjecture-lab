module
public import ExpUpper
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
@[expose] public section

namespace RobustSumset

theorem cube_required_translates (k:ℕ)(C:Finset ℤ)(hC:C⊆cube (12*k))
    (hs:robustMinimum (cube (12*k)) (cube (12*k))≤(sumset (cube (12*k)) C).card):
    ((7/6:ℝ)^k-6)*(robustMinimum (cube (12*k)) (cube (12*k)):ℝ) ≤
      (C.card:ℝ)*(cube (12*k)).card := by
  let s : ℝ := robustMinimum (cube (12*k)) (cube (12*k))
  have h1 : s ≤ ((sumset (cube (12*k)) C).card:ℝ) := by dsimp [s]; exact_mod_cast hs
  have h2 := cube_upper_exp k C hC
  have h3 := robust_cube_lower (12*k) (robust_bits (12*k))
  change (3:ℝ)^(12*k)/6≤s at h3
  have h3' : (3:ℝ)^(12*k)≤6*s := by linarith
  have hp : 0<(6/7:ℝ)^k := by positivity
  have hm : s≤(6/7:ℝ)^k*(6*s+(C.card:ℝ)*(2:ℝ)^(12*k)) :=
    (h1.trans h2).trans (mul_le_mul_of_nonneg_left (add_le_add_left h3' _) hp.le)
  have hd : s/(6/7:ℝ)^k≤6*s+(C.card:ℝ)*(2:ℝ)^(12*k) :=
    (div_le_iff₀ hp).2 (by simpa only [mul_comm] using hm)
  have he : s/(6/7:ℝ)^k=(7/6:ℝ)^k*s := by
    rw [div_eq_mul_inv,←inv_pow]
    norm_num
    ring
  rw [he] at hd
  rw [cube_card,Nat.cast_pow,Nat.cast_ofNat]
  change ((7/6:ℝ)^k-6)*s≤_
  linarith only [hd]

theorem power_growth (k:ℕ) : 1+(k:ℝ)/6≤(7/6:ℝ)^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      rw [pow_succ,Nat.cast_succ]
      have hk : 0≤(k:ℝ) := by positivity
      linarith only [ih,hk]

/-- Published Question 7 from Bollobás–Leader–Tiba, Israel J. Math. (2025), is false. -/
theorem blt_question7_false : ¬ Question7 := by
  rintro ⟨c,hc,h⟩
  obtain ⟨k,hk⟩ := exists_nat_gt (6*(c+6))
  have hg := power_growth k
  have hk' : c<(7/6:ℝ)^k-6 := by linarith
  let A:=cube (12*k)
  have hA : 0<A.card := by dsimp [A]; rw [cube_card]; positivity
  obtain ⟨C,hC,hcap,hs⟩ := h A A rfl hA
  have hres := cube_required_translates k C hC hs
  have hcap' := (le_div_iff₀ (by exact_mod_cast hA : 0<(A.card:ℝ))).1 hcap
  have hpos : (0:ℝ)<(robustMinimum A A:ℝ) := by
    have hlow := robust_cube_lower (12*k) (robust_bits (12*k))
    have hp : 0<(3:ℝ)^(12*k)/6 := by positivity
    exact hp.trans_le hlow
  have hcontra := mul_lt_mul_of_pos_right hk' hpos
  change ((7/6:ℝ)^k-6)*(robustMinimum A A:ℝ) ≤ (C.card:ℝ)*A.card at hres
  linarith only [hres,hcap',hcontra]

/-- A quantitative infinite family: every successful translate set must exceed
the conjectured scale by an exponentially growing factor in k. -/
theorem blt_question7_quantitative (k:ℕ) :
    ∃ A:Finset ℤ, A.card=2^(12*k) ∧
      (3:ℝ)^(12*k)/6≤(robustMinimum A A:ℝ) ∧
      ∀ C⊆A, robustMinimum A A≤(sumset A C).card →
        ((7/6:ℝ)^k-6)*(robustMinimum A A:ℝ)≤(C.card:ℝ)*A.card := by
  exact ⟨cube (12*k),cube_card _,robust_cube_lower _ (robust_bits _),
    fun C hC hs=>cube_required_translates k C hC hs⟩

#print axioms blt_question7_false
#print axioms blt_question7_quantitative
end RobustSumset
