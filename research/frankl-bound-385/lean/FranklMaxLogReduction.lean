import FranklMaxLogInterval
namespace FranklMaxCert
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-- Exact rational (unrounded) log mantissa endpoint pair, computed by odd Taylor sums. -/
def mantPsi (q:ℚ) : ℚ := (q-1)/(q+1)
def mantLogLo (n:ℕ) (q:ℚ) : ℚ := oddLogSum n (mantPsi q)
def mantLogHi (n:ℕ) (q:ℚ) : ℚ := mantLogLo n q+oddLogErr n (mantPsi q)

/-- Reduction to a nonnegative atanh parameter holds for every mantissa >=1.
Applications use [1,2] to keep it <=1/3. -/
theorem log_mant_bounds (n:ℕ) {q:ℚ} (hq:1≤q):
    ((mantLogLo n q:ℚ):ℝ) ≤ Real.log (q:ℝ) ∧ Real.log (q:ℝ) ≤ ((mantLogHi n q:ℚ):ℝ) := by
  have hd:0<q+1:=by linarith
  have ht:0≤mantPsi q:=div_nonneg (sub_nonneg.mpr hq) hd.le
  have ht':mantPsi q<1:=by unfold mantPsi;rw [div_lt_one hd];linarith
  apply log_q_enclosure (t:=mantPsi q) n ht ht' _ (le_refl _) (le_refl _)
  unfold mantPsi;field_simp;ring

def scaleLogLo (n:ℕ) (q:ℚ) (e:ℤ):ℚ := mantLogLo n q + if 0≤e then (e:ℚ)*mantLogLo n 2 else (e:ℚ)*mantLogHi n 2
def scaleLogHi (n:ℕ) (q:ℚ) (e:ℤ):ℚ := mantLogHi n q + if 0≤e then (e:ℚ)*mantLogHi n 2 else (e:ℚ)*mantLogLo n 2

/-- The integer binary exponent is supplied by the certificate and hence needs no trust. -/
theorem log_rat_scaled (n:ℕ) {x q:ℚ} {e:ℤ} (hq:1≤q) (hx:x=q*(2:ℚ)^e):
    ((scaleLogLo n q e:ℚ):ℝ) ≤ Real.log (x:ℝ) ∧ Real.log (x:ℝ) ≤ ((scaleLogHi n q e:ℚ):ℝ) := by
  have hr:0<(q:ℝ):=by exact_mod_cast (by linarith : 0<q)
  have hxr:(x:ℝ)=q*(2:ℝ)^e:=by rw [hx,Rat.cast_mul,Rat.cast_zpow];norm_num
  rw [hxr,Real.log_mul hr.ne' (zpow_pos (by norm_num) e).ne',Real.log_zpow]
  have h1:=log_mant_bounds n hq
  have h2:=log_mant_bounds n (show (1:ℚ)≤2 by norm_num)
  push_cast at h2
  by_cases he:0≤e
  · have hr':0≤(e:ℝ):=by exact_mod_cast he
    simp [scaleLogLo,scaleLogHi,he]
    exact ⟨add_le_add h1.1 (mul_le_mul_of_nonneg_left h2.1 hr'),add_le_add h1.2 (mul_le_mul_of_nonneg_left h2.2 hr')⟩
  · have hr':(e:ℝ)≤0:=by exact_mod_cast (le_of_not_ge he)
    simp [scaleLogLo,scaleLogHi,he]
    exact ⟨add_le_add h1.1 (mul_le_mul_of_nonpos_left h2.2 hr'),add_le_add h1.2 (mul_le_mul_of_nonpos_left h2.1 hr')⟩

/-- Measured single-value arithmetic: proof by ordinary kernel `decide`, no native axiom. -/
theorem log_two_20digits : (69314718055994530941:ℝ)/10^20 ≤ Real.log 2 ∧
    Real.log 2 ≤ (69314718055994530942:ℝ)/10^20 := by
  have h:=log_q_enclosure (q:=2) (t:=1/3) (lo:=69314718055994530941/10^20)
    (hi:=69314718055994530942/10^20) 22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

#print axioms log_mant_bounds
#print axioms log_rat_scaled
#print axioms log_two_20digits
end FranklMaxCert
