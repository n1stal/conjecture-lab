module
public import RootSumAdaptive

@[expose] public section
noncomputable section
namespace Erdos1976RootSum
open Real Set

def correction (m T v : ℝ) : ℝ := hypG (T*v)-hypG (m*v)
def correctionSlope (m T v : ℝ) : ℝ := T*hypSlope (T*v)-m*hypSlope (m*v)
def correctionCurv (m T v : ℝ) : ℝ := T^2*hypCurv (T*v)-m^2*hypCurv (m*v)

theorem hasDerivAt_correction {m T v : ℝ} (hm : 0<m) (hT : 0<T) (hv : 0<v) :
    HasDerivAt (correction m T) (correctionSlope m T v) v := by
  have h1 := (hasDerivAt_hypG (mul_pos hT hv)).comp v
    ((hasDerivAt_id v).const_mul T)
  have h2 := (hasDerivAt_hypG (mul_pos hm hv)).comp v
    ((hasDerivAt_id v).const_mul m)
  convert h1.sub h2 using 1
  all_goals
    first
    | (funext y; simp [correction,correctionSlope,Function.comp_def,id,Pi.add_apply,Pi.sub_apply,
        Pi.mul_apply,Pi.div_apply] <;> ring)
    | (simp [correction,correctionSlope,Function.comp_def,id] <;> ring)

theorem hasDerivAt_correctionSlope {m T v : ℝ} (hm : 0<m) (hT : 0<T) (hv : 0<v) :
    HasDerivAt (correctionSlope m T) (correctionCurv m T v) v := by
  have h1 := ((hasDerivAt_hypSlope (mul_pos hT hv)).comp v
    ((hasDerivAt_id v).const_mul T)).const_mul T
  have h2 := ((hasDerivAt_hypSlope (mul_pos hm hv)).comp v
    ((hasDerivAt_id v).const_mul m)).const_mul m
  convert h1.sub h2 using 1
  all_goals
    first
    | (funext y; simp [correctionSlope,correctionCurv,Function.comp_def,id,Pi.add_apply,Pi.sub_apply,
        Pi.mul_apply,Pi.div_apply] <;> ring)
    | (simp [correctionSlope,correctionCurv,Function.comp_def,id] <;> ring)

theorem correctionSlope_bounds {m T v : ℝ} (hm : 0<m) (hmT : m≤T) (hv : 0<v) :
    0≤correctionSlope m T v ∧ correctionSlope m T v≤T^2*v/3 := by
  have hT := hm.trans_le hmT
  have h1 := hypSlope_bounds (mul_pos hm hv)
  have h2 := hypSlope_bounds (mul_pos hT hv)
  have hmono := hypSlope_mono (show m*v ∈ Ioi (0:ℝ) from mul_pos hm hv)
    (show T*v ∈ Ioi (0:ℝ) from mul_pos hT hv)
    (mul_le_mul_of_nonneg_right hmT hv.le)
  unfold correctionSlope
  constructor
  · exact sub_nonneg.mpr (mul_le_mul hmT hmono h1.1.le hT.le)
  · have hA := mul_le_mul_of_nonneg_left h2.2 hT.le
    have hB := mul_nonneg hm.le h1.1.le
    nlinarith

theorem correctionCurv_le {m T v : ℝ} (hm : 0<m) (hT : 0<T) (hv : 0<v) :
    correctionCurv m T v≤T^2/3 := by
  have h1 := hypCurv_bounds (mul_pos hm hv)
  have h2 := hypCurv_bounds (mul_pos hT hv)
  unfold correctionCurv
  have hA := mul_le_mul_of_nonneg_left h2.2 (sq_nonneg T)
  have hB := mul_nonneg (sq_nonneg m) h1.1
  nlinarith

/-- The same logarithmic factor used in the matched-product estimate. -/
def factorLog (m T : ℝ) (u : ℝ→ℝ) (x : ℝ) : ℝ :=
  log T+log x+(hypG (m*x)+hypG (T*x)+correction m T (u x))/2

def factorSlope (m T : ℝ) (u u' : ℝ→ℝ) (x : ℝ) : ℝ :=
  x⁻¹+(m*hypSlope (m*x)+T*hypSlope (T*x)+
    correctionSlope m T (u x)*u' x)/2

def factorCurv (m T : ℝ) (u u' u'' : ℝ→ℝ) (x : ℝ) : ℝ :=
  -(x^2)⁻¹+(m^2*hypCurv (m*x)+T^2*hypCurv (T*x)+
    correctionCurv m T (u x)*(u' x)^2+correctionSlope m T (u x)*u'' x)/2

theorem factorLog_eq {m T x : ℝ} {u : ℝ→ℝ}
    (hm : 0<m) (hT : 0<T) (hx : 0<x) (hu : 0<u x) :
    factorLog m T u x =
      (log (sinh (m*x))+log (sinh (T*x))+log (sinh (T*u x))-
        log (sinh (m*u x)))/2 := by
  unfold factorLog correction hypG
  rw [Real.log_mul hm.ne' hx.ne',Real.log_mul hT.ne' hx.ne',
    Real.log_mul hT.ne' hu.ne',Real.log_mul hm.ne' hu.ne']
  ring

theorem hasDerivAt_factorLog {m T x : ℝ} {u u' : ℝ→ℝ}
    (hm : 0<m) (hT : 0<T) (hx : 0<x) (hu : 0<u x)
    (hdu : HasDerivAt u (u' x) x) :
    HasDerivAt (factorLog m T u) (factorSlope m T u u' x) x := by
  have h1 := (hasDerivAt_hypG (mul_pos hm hx)).comp x
    ((hasDerivAt_id x).const_mul m)
  have h2 := (hasDerivAt_hypG (mul_pos hT hx)).comp x
    ((hasDerivAt_id x).const_mul T)
  have h3 := (hasDerivAt_correction hm hT hu).comp x hdu
  have h4 := (hasDerivAt_log hx.ne').const_add (log T)
  convert h4.add (((h1.add h2).add h3).div_const 2) using 1
  all_goals
    first
    | (funext y; simp [factorLog,factorSlope,Function.comp_def,id,Pi.add_apply,Pi.sub_apply,
        Pi.mul_apply,Pi.div_apply] <;> ring)
    | (simp [factorLog,factorSlope,Function.comp_def,id] <;> ring)

theorem hasDerivAt_factorSlope {m T x : ℝ} {u u' u'' : ℝ→ℝ}
    (hm : 0<m) (hT : 0<T) (hx : 0<x) (hu : 0<u x)
    (hdu : HasDerivAt u (u' x) x) (hdu' : HasDerivAt u' (u'' x) x) :
    HasDerivAt (factorSlope m T u u') (factorCurv m T u u' u'' x) x := by
  have h1 := ((hasDerivAt_hypSlope (mul_pos hm hx)).comp x
    ((hasDerivAt_id x).const_mul m)).const_mul m
  have h2 := ((hasDerivAt_hypSlope (mul_pos hT hx)).comp x
    ((hasDerivAt_id x).const_mul T)).const_mul T
  have h3 := ((hasDerivAt_correctionSlope hm hT hu).comp x hdu).mul hdu'
  convert (hasDerivAt_inv hx.ne').add (((h1.add h2).add h3).div_const 2) using 1
  all_goals
    first
    | (funext y; simp [factorSlope,factorCurv,Function.comp_def,id,Pi.add_apply,Pi.sub_apply,
        Pi.mul_apply,Pi.div_apply] <;> ring)
    | (simp [factorSlope,factorCurv,Function.comp_def,id] <;> ring)

theorem quadSlope_one {m T : ℝ} (hm : 0<m) (hT : 0<T) :
    factorSlope m T adaptiveQuad adaptiveQuadSlope 1 = T*cosh T/sinh T := by
  unfold factorSlope adaptiveQuad adaptiveQuadSlope correctionSlope hypSlope
  norm_num
  field_simp [(Real.sinh_pos_iff.mpr hm).ne',(Real.sinh_pos_iff.mpr hT).ne',
    hm.ne',hT.ne']
  <;> ring

theorem tangent_slope_gt_one {T : ℝ} (hT : 0<T) :
    1<T*cosh T/sinh T := by
  have h := (hypSlope_bounds hT).1
  unfold hypSlope at h
  have h1 : T⁻¹<cosh T/sinh T := sub_pos.mp h
  have h2 := mul_lt_mul_of_pos_left h1 hT
  rw [mul_inv_cancel₀ hT.ne'] at h2
  simpa [mul_div_assoc] using h2

theorem factorLog_one {m T : ℝ} (hm : 0<m) (hT : 0<T) :
    factorLog m T adaptive 1 = log (sinh T) := by
  rw [factorLog_eq hm hT (by norm_num) (by rw [adaptive_one]; norm_num),adaptive_one]
  simp only [mul_one]
  ring

theorem factorLog_quad_eq {m T x : ℝ} (hx : x≤breakpoint) :
    factorLog m T adaptive x = factorLog m T adaptiveQuad x := by
  simp [factorLog,adaptive,if_pos hx]

theorem factorLog_linear_eq {m T x : ℝ} (hx : breakpoint≤x) :
    factorLog m T adaptive x = factorLog m T (fun x=>2*x) x := by
  unfold factorLog
  rw [adaptive_eq_linear hx]

theorem factorLog_seam (m T : ℝ) :
    factorLog m T adaptiveQuad breakpoint = factorLog m T (fun x=>2*x) breakpoint := by
  simp [factorLog,adaptiveQuad_breakpoint]

end Erdos1976RootSum
