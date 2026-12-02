module

public import SchurAlgebraFast

@[expose] public section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace SchurPisot

theorem p1_bounds (a : ℝ) (ha : 1/3 ≤ a) (hb : a ≤ 10/29) :
    -1 < p1 a ∧ p1 a < 1 := by
  have he := E_neg a ha hb
  have hpa : 0 < a := by linarith
  have hq : 0 < 1-a^2 := by nlinarith
  unfold p1
  constructor
  · apply (lt_div_iff₀ hq).mpr
    linarith
  · apply (div_lt_iff₀ hq).mpr
    linarith

theorem p2_bounds (a : ℝ) (ha : 1/3 ≤ a) (hb : a ≤ 10/29) :
    -1 < p2 a ∧ p2 a < 1 := by
  have he := E_neg a ha hb
  have ht := T_neg a ha hb
  have hu := U_neg a ha hb
  have hpa : 0 < a := by linarith
  have hqa : 0 < 1-a := by linarith
  have hd : 0 < -(5*a*(2*a^2+5*a-2)) := by
    have hh := mul_pos (show 0 < 5*a by positivity) he
    linarith
  have hp : p2 a = (5*a^4+12*a^3+13*a-5)/(-(5*a*(2*a^2+5*a-2))) := by
    unfold p2; rw [div_neg,neg_div]
  rw [hp]
  constructor
  · apply (lt_div_iff₀ hd).mpr
    have h := mul_pos hqa ht
    unfold T at h
    nlinarith
  · apply (div_lt_iff₀ hd).mpr
    have h := mul_pos (show 0 < a+1 by linarith) hu
    unfold U at h
    nlinarith

theorem p3_39_minus_one (a : ℝ) (ht : T a ≠ 0) (hu : U a ≠ 0) :
  p3 a 39 - 1 = 5*a*V a/(T a * U a) := by
  change (25*a^6+125*a^5-10*a^4*39+469*a^4-25*a^3*39+720*a^3+10*a^2*39-469*a^2+125*a-25)/(T a*U a)-1 = 5*a*V a/(T a*U a)
  have hd := mul_ne_zero ht hu
  apply mul_right_cancel₀ hd
  rw [sub_mul, div_mul_cancel₀ _ hd, one_mul, div_mul_cancel₀ _ hd]
  unfold V T U
  ring

theorem p3_40_minus_one (a : ℝ) (ht : T a ≠ 0) (hu : U a ≠ 0) :
  p3 a 40 - 1 = 5*a*(a^4-6*a^2+5*a-1)/(T a * U a) := by
  change (25*a^6+125*a^5-10*a^4*40+469*a^4-25*a^3*40+720*a^3+10*a^2*40-469*a^2+125*a-25)/(T a*U a)-1 = 5*a*(a^4-6*a^2+5*a-1)/(T a*U a)
  have hd := mul_ne_zero ht hu
  apply mul_right_cancel₀ hd
  rw [sub_mul, div_mul_cancel₀ _ hd, one_mul, div_mul_cancel₀ _ hd]
  unfold T U
  ring

theorem p3_39_plus_one (a : ℝ) (ht : T a ≠ 0) (hu : U a ≠ 0) :
  p3 a 39 + 1 = (2*a^2+5*a-2)*(25*a^4+60*a^3-51*a^2-65*a+25)/(T a * U a) := by
  change (25*a^6+125*a^5-10*a^4*39+469*a^4-25*a^3*39+720*a^3+10*a^2*39-469*a^2+125*a-25)/(T a*U a)+1 = (2*a^2+5*a-2)*(25*a^4+60*a^3-51*a^2-65*a+25)/(T a*U a)
  have hd := mul_ne_zero ht hu
  apply mul_right_cancel₀ hd
  rw [add_mul, div_mul_cancel₀ _ hd, one_mul, div_mul_cancel₀ _ hd]
  unfold T U
  ring

theorem exclude_40 (a : ℝ) (ha : 1/3 ≤ a) (hb : a ≤ 10/29) :
    1 < p3 a 40 := by
  have ht : T a < 0 := by linarith [T_neg a ha hb]
  have hu : U a < 0 := by linarith [U_neg a ha hb]
  have hq : 0 < 5*a := by linarith
  have h := div_pos (mul_pos hq (B40_pos a ha hb)) (mul_pos_of_neg_of_neg ht hu)
  rw [← p3_40_minus_one a (ne_of_lt ht) (ne_of_lt hu)] at h
  linarith

theorem a_range (a a0 : ℝ) (ha : 1/3 ≤ a) (hb : a ≤ 10/29)
    (h0l : 34114/100000 ≤ a0) (_h0u : a0 ≤ 34115/100000)
    (hV : V a0 = 0) (hlo : -1 ≤ p3 a 39) (hhi : p3 a 39 ≤ 1) :
    3359/10000 < a ∧ a ≤ a0 := by
  have ht : T a < 0 := by linarith [T_neg a ha hb]
  have hu : U a < 0 := by linarith [U_neg a ha hb]
  have hd := mul_pos_of_neg_of_neg ht hu
  constructor
  · by_contra! hc
    have he : 2*a^2+5*a-2 < 0 := by linarith [E_neg a ha hb]
    have hx := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos he (smallA_pos a ha hc)) hd
    rw [← p3_39_plus_one a (ne_of_lt ht) (ne_of_lt hu)] at hx
    linarith
  · by_contra! hc
    have hL := L_pos a0 a (by linarith) (by linarith) ha hb
    have hh := mul_pos (sub_pos.mpr hc) hL
    rw [← L_ident, hV, sub_zero] at hh
    have h := div_pos (mul_pos (show 0 < 5*a by linarith) hh) hd
    rw [← p3_39_minus_one a (ne_of_lt ht) (ne_of_lt hu)] at h
    linarith

theorem lower_num_positive (a a0 c c0 : ℝ)
  (ha : 3359/10000 ≤ a) (haa0 : a ≤ a0)
  (h0l : 34114/100000 ≤ a0) (h0u : a0 ≤ 34115/100000)
  (hc : 1/3 ≤ c) (hcc0 : c < c0)
  (hc0l : 35843/100000 ≤ c0) (hc0u : c0 ≤ 35844/100000)
  (hV : V a0 = 0) (hW : W c0 = 0) : 0 < N a c := by
  have hzero := N_zero a0 c0 hV hW (by linarith) (by linarith)
  have hK := K_pos a a0 c0 ha (by linarith) (by linarith) (by linarith) hc0l (by linarith)
  have h := mul_nonneg (sub_nonneg.mpr haa0) (le_of_lt hK)
  rw [← K_ident, hzero, sub_zero] at h
  have hJ := J_pos a c c0 ha (by linarith) hc (by linarith) (by linarith) (by linarith)
  have hh := mul_pos (sub_pos.mpr hcc0) hJ
  rw [← J_ident] at hh
  linarith

theorem step_den_pos (p c z : ℝ) (hp : |p| ≤ 1) (hc : 0 ≤ c) (hc1 : c < 1) (hz : |z| ≤ 1) :
  0 < 1-p*c*z := by
  have h := mul_le_mul (mul_le_mul_of_nonneg_right hp hc) hz (abs_nonneg _) (by linarith)
  have h2 : p*c*z ≤ |p| * c * |z| := by
    calc
      p*c*z ≤ |p*c*z| := le_abs_self _
      _ = |p| * c * |z| := by rw [abs_mul,abs_mul,abs_of_nonneg hc]
  linarith

theorem step_bounds (p c z : ℝ) (hp : |p| ≤ 1) (hc : 0 ≤ c) (hc1 : c < 1) (hz : |z| ≤ 1) :
  |step p c z| ≤ 1 := by
  have hd := step_den_pos p c z hp hc hc1 hz
  obtain ⟨hpl,hpu⟩ := abs_le.mp hp
  obtain ⟨hzl,hzu⟩ := abs_le.mp hz
  have hczl : -c ≤ c*z := by nlinarith
  have hczu : c*z ≤ c := by nlinarith
  apply abs_le.mpr
  unfold step
  constructor
  · apply (le_div_iff₀ hd).mpr
    nlinarith [mul_nonneg (show 0 ≤ 1+p by linarith) (show 0 ≤ 1-c*z by linarith)]
  · apply (div_le_iff₀ hd).mpr
    nlinarith [mul_nonneg (show 0 ≤ 1-p by linarith) (show 0 ≤ 1+c*z by linarith)]

theorem step_antitone (p c z w : ℝ) (hp : |p| ≤ 1) (hc : 0 ≤ c) (hc1 : c < 1)
  (hz : |z| ≤ 1) (hw : |w| ≤ 1) (hzw : z ≤ w) : step p c w ≤ step p c z := by
  have hd1 := step_den_pos p c z hp hc hc1 hz
  have hd2 := step_den_pos p c w hp hc hc1 hw
  unfold step
  apply (div_le_div_iff₀ hd2 hd1).mpr
  have hpp : 0 ≤ 1-p^2 := by
    have h := abs_le.mp hp
    nlinarith [mul_nonneg (show 0 ≤ 1-p by linarith) (show 0 ≤ 1+p by linarith)]
  nlinarith [mul_nonneg (mul_nonneg hc (sub_nonneg.mpr hzw)) hpp]


theorem step_cross (p c z m n k l : ℝ)
  (hd : 1-p*c*z ≠ 0) (hp : n*p=m) (hz : l*z=k) :
  (n*l-m*c*k)*step p c z = m*l-c*n*k := by
  have h : (1-p*c*z)*step p c z = p-c*z := by
    unfold step
    exact mul_div_cancel₀ _ hd
  calc
    (n*l-m*c*k)*step p c z = (n*l)*(1-p*c*z)*step p c z := by rw [← hp,← hz]; ring
    _ = (n*l)*((1-p*c*z)*step p c z) := by ring
    _ = (n*l)*(p-c*z) := by rw [h]
    _ = m*l-c*n*k := by rw [← hp,← hz]; ring

theorem composition_value (a c : ℝ) (ha : 1/3 ≤ a) (hb : a ≤ 10/29) (hc : 0 ≤ c) (hc1 : c < 1)
  (h3 : |p3 a 39| ≤ 1) :
  D a c * step a c (step (p1 a) c (step (p2 a) c (step (p3 a 39) c (-1)))) = N a c := by
  have hpa : |a| ≤ 1 := by apply abs_le.mpr; constructor <;> linarith
  have hp1 : |p1 a| ≤ 1 := by
    obtain ⟨h,l⟩ := p1_bounds a ha hb
    exact abs_le.mpr ⟨h.le,l.le⟩
  have hp2 : |p2 a| ≤ 1 := by
    obtain ⟨h,l⟩ := p2_bounds a ha hb
    exact abs_le.mpr ⟨h.le,l.le⟩
  let z4 : ℝ := -1
  let z3 := step (p3 a 39) c z4
  let z2 := step (p2 a) c z3
  let z1 := step (p1 a) c z2
  let z0 := step a c z1
  have hz4 : |z4| ≤ 1 := by norm_num [z4]
  have hz3 := step_bounds (p3 a 39) c z4 h3 hc hc1 hz4
  have hz2 := step_bounds (p2 a) c z3 hp2 hc hc1 hz3
  have hz1 := step_bounds (p1 a) c z2 hp1 hc hc1 hz2
  let d3 := T a * U a
  let n3 := 25*a^6+125*a^5-10*a^4*39+469*a^4-25*a^3*39+720*a^3+10*a^2*39-469*a^2+125*a-25
  let d2 := 5*a*(2*a^2+5*a-2)
  let n2 := -(5*a^4+12*a^3+13*a-5)
  let d1 := 1-a^2
  let n1 := a^2+5*a-1
  have hd3 : d3 ≠ 0 := mul_ne_zero (by linarith [T_neg a ha hb]) (by linarith [U_neg a ha hb])
  have hd2 : d2 ≠ 0 := by
    dsimp [d2]
    exact mul_ne_zero (by positivity) (by linarith [E_neg a ha hb])
  have hd1 : d1 ≠ 0 := by dsimp [d1]; nlinarith
  have hn3 : d3 * p3 a 39 = n3 := by
    change d3 * (n3/d3) = n3
    exact mul_div_cancel₀ _ hd3
  have hn2 : d2 * p2 a = n2 := by
    change d2 * (n2/d2) = n2
    exact mul_div_cancel₀ _ hd2
  have hn1 : d1 * p1 a = n1 := by
    change d1 * (n1/d1) = n1
    exact mul_div_cancel₀ _ hd1
  let l3 := d3*1-n3*c*(-1)
  let k3 := n3*1-c*d3*(-1)
  have h3c : l3*z3=k3 := step_cross (p3 a 39) c z4 n3 d3 (-1) 1
      (step_den_pos _ _ _ h3 hc hc1 hz4).ne' hn3 (by norm_num [z4])
  let l2 := d2*l3-n2*c*k3
  let k2 := n2*l3-c*d2*k3
  have h2c : l2*z2=k2 := step_cross (p2 a) c z3 n2 d2 k3 l3
      (step_den_pos _ _ _ hp2 hc hc1 hz3).ne' hn2 h3c
  let l1 := d1*l2-n1*c*k2
  let k1 := n1*l2-c*d1*k2
  have h1c : l1*z1=k1 := step_cross (p1 a) c z2 n1 d1 k2 l2
      (step_den_pos _ _ _ hp1 hc hc1 hz2).ne' hn1 h2c
  let l0 := 1*l1-a*c*k1
  let k0 := a*l1-c*1*k1
  have h0c : l0*z0=k0 := step_cross a c z1 a 1 k1 l1
      (step_den_pos _ _ _ hpa hc hc1 hz1).ne' (one_mul a) h1c
  let f := 5*a*(a-1)*(a+1)*(2*a^2+5*a-2)*U a
  have hf : f ≠ 0 := by
    dsimp [f]
    repeat' apply mul_ne_zero
    all_goals first | positivity | linarith [E_neg a ha hb,U_neg a ha hb]
  have hl : l0 = f*D a c := by
    dsimp only [l0,l1,l2,l3,k1,k2,k3,d1,d2,d3,n1,n2,n3,f]
    unfold T U D
    ring
  have hk : k0 = f*N a c := by
    dsimp only [k0,l1,l2,l3,k1,k2,k3,d1,d2,d3,n1,n2,n3,f]
    unfold T U N
    ring
  rw [hl,hk,mul_assoc] at h0c
  exact mul_left_cancel₀ hf h0c

theorem contradiction_39 (a a0 c c0 : ℝ)
    (ha : 1/3 ≤ a) (hb : a ≤ 10/29)
    (h0l : 34114/100000 ≤ a0) (h0u : a0 ≤ 34115/100000)
    (hc : 1/3 ≤ c) (hcc0 : c < c0)
    (hc0l : 35843/100000 ≤ c0) (hc0u : c0 ≤ 35844/100000)
    (hV : V a0 = 0) (hW : W c0 = 0)
    (h3 : |p3 a 39| ≤ 1)
    (hbound : step a c (step (p1 a) c (step (p2 a) c (step (p3 a 39) c (-1)))) ≤ 0) : False := by
  obtain ⟨hA,hAA⟩ := a_range a a0 ha hb h0l h0u hV (abs_le.mp h3).1 (abs_le.mp h3).2
  have hn := lower_num_positive a a0 c c0 hA.le hAA h0l h0u hc hcc0 hc0l hc0u hV hW
  have hd := D_pos a c hA.le (by linarith) hc (by linarith)
  have h := composition_value a c ha hb (by linarith) (by linarith) h3
  have h' := mul_nonpos_of_nonneg_of_nonpos hd.le hbound
  rw [h] at h'
  linarith

end SchurPisot
