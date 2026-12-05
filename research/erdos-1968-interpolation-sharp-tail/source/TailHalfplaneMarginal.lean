module
public import TailHalfplaneLaw
public import TailRowSmall

@[expose] public section
noncomputable section
namespace Erdos1968Tail
open MeasureTheory Set Filter Complex Real
open scoped ENNReal Topology

private theorem arctan_lipschitz_real (x y:ℝ) : |Real.arctan x-Real.arctan y|≤|x-y| := by
  have h := (convex_univ : Convex ℝ (univ:Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f:=Real.arctan) (C:=1) (fun t _=>Real.differentiableAt_arctan t)
    (fun t _=>by
      rw [Real.deriv_arctan,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact (div_le_one (by positivity : 0<1+t^2)).mpr (by linarith [sq_nonneg t]))
    (mem_univ y) (mem_univ x)
  simpa only [Real.norm_eq_abs,one_mul] using h

/-- Uniform interval probability stability on the needed entire bounded
range of centers and widths. Explicit location and scale discrepancy
comes from the complex norm, not a pointwise distribution heuristic. -/
theorem poisson_interval_stability (M γ a W ε:ℝ)(z:ℂ)
    (hγ:0<γ)(hε:0≤ε)(hε2:ε≤1/2)(ha:|a|≤1)(hW0:0≤W)(hW2:W≤2)
    (hz:‖z-((M:ℂ)-(γ:ℂ)*Complex.I)‖≤ε*γ) :
    (Real.arctan (a+W)-Real.arctan (a-W))/Real.pi-(16/Real.pi)*ε ≤
      ∫ t in Icc (M+(a-W)*γ) (M+(a+W)*γ),poissonKernel (-z.im) (t-z.re) ∂volume := by
  let b := -z.im
  have hRe : |z.re-M|≤ε*γ := by
    have h := (Complex.abs_re_le_norm (z-((M:ℂ)-(γ:ℂ)*Complex.I))).trans hz
    simpa [Complex.sub_re,Complex.mul_re] using h
  have hIm : |b-γ|≤ε*γ := by
    have h := (Complex.abs_im_le_norm (z-((M:ℂ)-(γ:ℂ)*Complex.I))).trans hz
    have he : (z-((M:ℂ)-(γ:ℂ)*Complex.I)).im = -(b-γ) := by
      simp [b,Complex.sub_im,Complex.mul_im] <;> ring
    rw [he,abs_neg] at h
    exact h
  have hb : 0<b := by
    have h := (abs_le.mp hIm).1
    nlinarith [mul_nonneg hε hγ.le]
  have hbh : γ/2≤b := by nlinarith [(abs_le.mp hIm).1]
  have hnormalized (q:ℝ)(hq:|q|≤3) :
      |(M+q*γ-z.re)/b-q|≤8*ε := by
    have he : (M+q*γ-z.re)/b-q = (M-z.re+q*(γ-b))/b := by
      field_simp [hb.ne'] <;> ring
    rw [he,abs_div,abs_of_pos hb]
    apply (div_le_iff₀ hb).mpr
    have h1 : |M-z.re|≤ε*γ := by simpa only [abs_sub_comm] using hRe
    have h2 : |γ-b|≤ε*γ := by simpa only [abs_sub_comm] using hIm
    have hm : |q| * |γ-b|≤3*(ε*γ) :=
      mul_le_mul hq h2 (abs_nonneg _) (by norm_num)
    calc
      _ ≤ |M-z.re| + |q*(γ-b)| := abs_add_le _ _
      _≤(ε*γ)+3*(ε*γ) := by rw [abs_mul]; exact add_le_add h1 hm
      _≤8*ε*b := by nlinarith [mul_le_mul_of_nonneg_left hbh hε]
  have hqL : |a-W|≤3 := by
    calc
      _ ≤ |a| + |W| := abs_sub _ _
      _≤3 := by rw [abs_of_nonneg hW0]; linarith
  have hqU : |a+W|≤3 := by
    calc
      _ ≤ |a| + |W| := abs_add_le _ _
      _≤3 := by rw [abs_of_nonneg hW0]; linarith
  have hL := (arctan_lipschitz_real ((M+(a-W)*γ-z.re)/b) (a-W)).trans (hnormalized (a-W) hqL)
  have hU := (arctan_lipschitz_real ((M+(a+W)*γ-z.re)/b) (a+W)).trans (hnormalized (a+W) hqU)
  have hlu : M+(a-W)*γ≤M+(a+W)*γ := by nlinarith [mul_nonneg hW0 hγ.le]
  change _≤∫ t in Icc (M+(a-W)*γ) (M+(a+W)*γ),poissonKernel b (t-z.re) ∂volume
  rw [poisson_interval_integral b z.re _ _ hb hlu]
  have h1 := (abs_le.mp hL).2
  have h2 := (abs_le.mp hU).1
  apply (le_div_iff₀ Real.pi_pos).mpr
  have he : ((Real.arctan (a+W)-Real.arctan (a-W))/Real.pi-(16/Real.pi)*ε)*Real.pi=
      Real.arctan (a+W)-Real.arctan (a-W)-16*ε := by
    field_simp [Real.pi_ne_zero] <;> ring
  rw [he]
  linarith

private theorem cauchy_window_stable {n:ℕ} (nodes weights:Fin n→ℝ)
    (hw:∀i,0≤weights i)(hsum:∑i,weights i=1)
    (x h M γ a W ε:ℝ)(hh:0<h)(hγ:0<γ)(hε:0≤ε)(hε2:ε≤1/2)
    (ha:|a|≤1)(hW0:0≤W)(hW2:W≤2)
    (hz:‖cauchyTransform nodes weights ((x:ℂ)+(h:ℂ)*Complex.I)-((M:ℂ)-(γ:ℂ)*Complex.I)‖≤ε*γ) :
    (Real.arctan (a+W)-Real.arctan (a-W))/Real.pi-(16/Real.pi)*ε ≤
      (poissonMeasure h x).real {y:ℝ|a-W≤((cauchyTransform nodes weights (y:ℂ)).re-M)/γ ∧
        ((cauchyTransform nodes weights (y:ℂ)).re-M)/γ≤a+W} := by
  have he : {y:ℝ|a-W≤((cauchyTransform nodes weights (y:ℂ)).re-M)/γ ∧
        ((cauchyTransform nodes weights (y:ℂ)).re-M)/γ≤a+W} =
      cauchyIntervalSet nodes weights (M+(a-W)*γ) (M+(a+W)*γ) := by
    ext y
    simp only [mem_setOf_eq,cauchyIntervalSet,le_div_iff₀ hγ,div_le_iff₀ hγ]
    constructor <;> intro H <;> constructor <;> linarith [H.1,H.2]
  rw [he,cauchy_interval_measure nodes weights hw hsum x h _ _ hh (by nlinarith [mul_nonneg hW0 hγ.le])]
  exact poisson_interval_stability M γ a W ε _ hγ hε hε2 ha hW0 hW2 hz

/-- Uniform exact marginal lower bounds for both signed barycentric
Cauchy transforms. All node choices and all central windows are covered
by the same eventual n, because the row G estimate is uniform. -/
theorem row_marginal_eventual (h:ℝ)(hh:0<h)(ξ:ℝ)(hξ:0<ξ) :
    ∀ᶠ n:ℕ in atTop,∀ (R:Row n) (x a W:ℝ),x∈Icc (-1:ℝ) 1→|a|≤1→0≤W→W≤2→
      (Real.arctan (a+W)-Real.arctan (a-W))/Real.pi-ξ ≤
        (poissonMeasure h x).real {y:ℝ|a-W≤((rowM R (y:ℂ)+rowG R (y:ℂ)).re-
          (rowM R ((x:ℂ)+(h:ℂ)*Complex.I)).re)/rowGamma R h x ∧
          ((rowM R (y:ℂ)+rowG R (y:ℂ)).re-(rowM R ((x:ℂ)+(h:ℂ)*Complex.I)).re)/rowGamma R h x≤a+W} ∧
      (Real.arctan (a+W)-Real.arctan (a-W))/Real.pi-ξ ≤
        (poissonMeasure h x).real {y:ℝ|a-W≤((rowM R (y:ℂ)-rowG R (y:ℂ)).re-
          (rowM R ((x:ℂ)+(h:ℂ)*Complex.I)).re)/rowGamma R h x ∧
          ((rowM R (y:ℂ)-rowG R (y:ℂ)).re-(rowM R ((x:ℂ)+(h:ℂ)*Complex.I)).re)/rowGamma R h x≤a+W} := by
  let ε:ℝ := min (1/2) (ξ*Real.pi/16)
  have hε:0<ε := lt_min (by norm_num) (div_pos (mul_pos hξ Real.pi_pos) (by norm_num))
  have hε2:ε≤1/2 := min_le_left _ _
  have hξbound : (16/Real.pi)*ε≤ξ := by
    have H : ε≤ξ*Real.pi/16 := min_le_right _ _
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ Real.pi_pos).mpr
    linarith [H]
  filter_upwards [rowG_small_uniform h hh ε hε,eventually_ge_atTop (2:ℕ)] with n hn hn₂
  intro R x a W hx ha hW0 hW2
  let z:ℂ := (x:ℂ)+(h:ℂ)*Complex.I
  let M := (rowM R z).re
  let γ := rowGamma R h x
  have hγ : 0<γ := rowGamma_pos R (by omega) hh x
  have hM : rowM R z=(M:ℂ)-(γ:ℂ)*Complex.I := by
    apply Complex.ext
    · simp [M,Complex.mul_re,Complex.sub_re]
    · simp [M,γ,z,Complex.mul_im,Complex.sub_im,rowGamma_eq_neg_im]
  have hg : ‖rowG R z‖≤ε*γ := hn R x hx
  have hp : ‖cauchyTransform (node R) (fun i=>rowWeight R i+rowSignedWeight R i) z-
      ((M:ℂ)-(γ:ℂ)*Complex.I)‖≤ε*γ := by
    rw [←rowM_add_rowG,←hM]
    simpa using hg
  have hm : ‖cauchyTransform (node R) (fun i=>rowWeight R i-rowSignedWeight R i) z-
      ((M:ℂ)-(γ:ℂ)*Complex.I)‖≤ε*γ := by
    rw [←rowM_sub_rowG,←hM]
    have he : rowM R z-rowG R z-rowM R z= -rowG R z := by ring
    rw [he,norm_neg]
    exact hg
  have hP := cauchy_window_stable (node R) (fun i=>rowWeight R i+rowSignedWeight R i)
    (rowWeight_add_signed_nonneg R) (rowWeight_add_signed_sum_one R (by omega))
    x h M γ a W ε hh hγ hε.le hε2 ha hW0 hW2 hp
  have hN := cauchy_window_stable (node R) (fun i=>rowWeight R i-rowSignedWeight R i)
    (rowWeight_sub_signed_nonneg R) (rowWeight_sub_signed_sum_one R (by omega))
    x h M γ a W ε hh hγ hε.le hε2 ha hW0 hW2 hm
  simp_rw [←rowM_add_rowG] at hP
  simp_rw [←rowM_sub_rowG] at hN
  exact ⟨(sub_le_sub_left hξbound _).trans hP,(sub_le_sub_left hξbound _).trans hN⟩

#print axioms row_marginal_eventual
end Erdos1968Tail
