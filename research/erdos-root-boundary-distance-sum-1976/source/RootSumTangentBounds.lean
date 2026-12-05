module
public import RootSumTangentDeriv

@[expose] public section
noncomputable section
namespace Erdos1976RootSum
open Real Set

private theorem square_le {m T : ℝ} (hm : 0<m) (hmT : m≤T) : m^2≤T^2 :=
  pow_le_pow_left₀ hm.le hmT 2

theorem quadCurv_negative {m T x : ℝ} (hm : 0<m) (hmT : m≤T)
    (hTsq : T^2<1/8) (hx : 0<x) (hX : x≤3/2) :
    factorCurv m T adaptiveQuad adaptiveQuadSlope (fun _=>3) x<0 := by
  have hT := hm.trans_le hmT
  have hu := adaptiveQuad_pos hx
  have hM := hypCurv_bounds (mul_pos hm hx)
  have hN := hypCurv_bounds (mul_pos hT hx)
  have hC := correctionCurv_le hm hT hu
  have hS := (correctionSlope_bounds hm hmT hu).2
  have hq := adaptiveQuad_bounds hx.le hX
  have hqSq : (adaptiveQuadSlope x)^2≤25/4 := by
    have h := sq_le_sq.mpr (show |adaptiveQuadSlope x|≤|(5/2:ℝ)| by
      rw [abs_of_nonneg (by norm_num : (0:ℝ)≤5/2)]
      exact hq.2)
    nlinarith
  have hA : m^2*hypCurv (m*x)≤T^2/3 :=
    (mul_le_mul_of_nonneg_left hM.2 (sq_nonneg m)).trans (by linarith [square_le hm hmT])
  have hB := mul_le_mul_of_nonneg_left hN.2 (sq_nonneg T)
  have hD : correctionCurv m T (adaptiveQuad x)*(adaptiveQuadSlope x)^2≤(1/8)*(25/4)/3 := by
    calc
      _ ≤ T^2/3*(adaptiveQuadSlope x)^2 :=
        mul_le_mul_of_nonneg_right hC (sq_nonneg _)
      _ ≤ T^2/3*(25/4) :=
        mul_le_mul_of_nonneg_left hqSq (by positivity)
      _ ≤ (1/8)*(25/4)/3 := by linarith
  have hE : correctionSlope m T (adaptiveQuad x)*3≤(1/8)*(15/8) := by
    calc
      _ ≤ T^2*(adaptiveQuad x)/3*3 := mul_le_mul_of_nonneg_right hS (by norm_num)
      _ ≤ T^2*(15/8) := by
        nlinarith [mul_le_mul_of_nonneg_left hq.1 (sq_nonneg T)]
      _ ≤ _ := by linarith
  have hi : (4:ℝ)/9≤(x^2)⁻¹ := by
    apply (mul_le_mul_iff_left₀ (show 0<x^2 by positivity)).mp
    rw [inv_mul_cancel₀ (show x^2≠0 by positivity)]
    have hh := pow_le_pow_left₀ hx.le hX 2
    nlinarith
  unfold factorCurv
  dsimp only
  linarith

theorem quadSlope_tail_lt_one {m T x : ℝ} (hm : 0<m) (hmT : m≤T)
    (hTsq : T^2<1/8) (hx : 3/2≤x) (hX : x≤breakpoint) :
    factorSlope m T adaptiveQuad adaptiveQuadSlope x<1 := by
  have hT := hm.trans_le hmT
  have hx0 : 0<x := by linarith
  have hu := adaptiveQuad_pos hx0
  have hd : 0≤adaptiveQuadSlope x := by unfold adaptiveQuadSlope; linarith
  have h1 := (hypSlope_bounds (mul_pos hm hx0)).2
  have h2 := (hypSlope_bounds (mul_pos hT hx0)).2
  have h3 := (correctionSlope_bounds hm hmT hu).2
  have hA : m*hypSlope (m*x)≤x/24 := by
    calc
      _ ≤ m*(m*x/3) := mul_le_mul_of_nonneg_left h1 hm.le
      _ ≤ T^2*x/3 := by
        nlinarith [mul_le_mul_of_nonneg_right (square_le hm hmT) hx0.le]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hTsq.le hx0.le]
  have hB : T*hypSlope (T*x)≤x/24 := by
    have h := mul_le_mul_of_nonneg_left h2 hT.le
    nlinarith [mul_le_mul_of_nonneg_right hTsq.le hx0.le]
  have hC : correctionSlope m T (adaptiveQuad x)*adaptiveQuadSlope x≤
      adaptiveQuad x*adaptiveQuadSlope x/24 := by
    calc
      _ ≤ (T^2*adaptiveQuad x/3)*adaptiveQuadSlope x :=
        mul_le_mul_of_nonneg_right h3 hd
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hTsq.le (mul_nonneg hu.le hd)
        nlinarith
  have hg := intermediate_scalar_bound hx (hX.trans breakpoint_bounds.2.le)
  unfold factorSlope
  linarith

private theorem coth_double {x : ℝ} (hx : 0<x) :
    2*cosh (2*x)/sinh (2*x)=cosh x/sinh x+sinh x/cosh x := by
  rw [Real.sinh_two_mul,Real.cosh_two_mul]
  field_simp [(Real.sinh_pos_iff.mpr hx).ne',(Real.cosh_pos x).ne']
  <;> ring

theorem linearSlope_tail_lt_one {m T x : ℝ} (hm : 0<m) (hmT : m≤T)
    (hTmax : T<7/20) (hx : breakpoint≤x) :
    factorSlope m T (fun x=>2*x) (fun _=>2) x<1 := by
  have hT := hm.trans_le hmT
  have hx0 : 0<x := by linarith [breakpoint_bounds.1]
  have hM := mul_pos hm hx0
  have hN := mul_pos hT hx0
  have hM2 := mul_pos (by norm_num : (0:ℝ)<2) hM
  have hN2 := mul_pos (by norm_num : (0:ℝ)<2) hN
  have he : factorSlope m T (fun x=>2*x) (fun _=>2) x =
      (T*(cosh (T*x)/sinh (T*x))+2*T*(cosh (2*(T*x))/sinh (2*(T*x)))-
        m*(sinh (m*x)/cosh (m*x)))/2 := by
    unfold factorSlope correctionSlope hypSlope
    dsimp only
    rw [show T*(2*x)=2*(T*x) by ring,show m*(2*x)=2*(m*x) by ring]
    have hM' := coth_double hM
    have heM : 2*(cosh (2*(m*x))/sinh (2*(m*x))) =
        cosh (m*x)/sinh (m*x)+sinh (m*x)/cosh (m*x) := by
      rw [←hM']; ring
    rw [show (cosh (2*(m*x))/sinh (2*(m*x))) =
        (cosh (m*x)/sinh (m*x)+sinh (m*x)/cosh (m*x))/2 by linarith]
    have hmx : m*(m*x)⁻¹=x⁻¹ := by field_simp [hm.ne',hx0.ne']
    have hTx : T*(T*x)⁻¹=x⁻¹ := by field_simp [hT.ne',hx0.ne']
    have hmx2 : m*(2*(m*x))⁻¹=x⁻¹/2 := by field_simp [hm.ne',hx0.ne'] <;> ring
    have hTx2 : T*(2*(T*x))⁻¹=x⁻¹/2 := by field_simp [hT.ne',hx0.ne'] <;> ring
    nlinarith [hmx,hTx,hmx2,hTx2]
  rw [he]
  have hA := coth_le_one_add_inv hN
  have hB := coth_le_one_add_inv hN2
  have hC : 0≤m*(sinh (m*x)/cosh (m*x)) :=
    mul_nonneg hm.le (div_nonneg (Real.sinh_pos_iff.mpr hM).le (Real.cosh_pos _).le)
  have hTx : T*(T*x)⁻¹=x⁻¹ := by field_simp [hT.ne',hx0.ne']
  have hTx2 : 2*T*(2*(T*x))⁻¹=x⁻¹ := by field_simp [hT.ne',hx0.ne'] <;> ring
  have hh1 := mul_le_mul_of_nonneg_left hA hT.le
  have hh2 := mul_le_mul_of_nonneg_left hB (show 0≤2*T by positivity)
  have hb : (11:ℝ)/5<x := breakpoint_bounds.1.trans_le hx
  have hinv : x⁻¹<5/11 := by
    apply (mul_lt_mul_iff_left₀ hx0).mp
    rw [inv_mul_cancel₀ hx0.ne']
    linarith
  nlinarith

end Erdos1976RootSum
