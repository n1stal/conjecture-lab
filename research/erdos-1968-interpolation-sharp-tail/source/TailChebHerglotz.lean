module
public import TailChebStep
public import Mathlib.Analysis.Complex.MeanValue

@[expose] public section
noncomputable section
namespace Erdos1968Tail
open Set Filter Finset Polynomial MeasureTheory Complex Metric
open scoped BigOperators Classical ENNReal Topology Polynomial
open Erdos1991Cesaro

/-- Actual analytic Herglotz transform of the bounded reflected step data. -/
def chebHerglotz (n : ℕ) (q : Fin (n+n)→ℝ) (z : ℂ) : ℂ :=
  Real.circleAverage (fun ζ=>herglotzRieszKernel 0 z ζ • chebBoundary n q ζ) 0 1

theorem tail_not_sphere {z:ℂ} (hz:‖z‖<1) : z∉sphere (0:ℂ) |(1:ℝ)| := by
  simp [Metric.mem_sphere,dist_zero_right,ne_of_lt hz]

theorem chebHerglotz_diff {n : ℕ} (hn : 0<n) (q:Fin (n+n)→ℝ)
    (hq:∀i,|q i|≤1) {z:ℂ} (hz:‖z‖<1) : DifferentiableAt ℂ (chebHerglotz n q) z :=
  (hasDerivAt_circleAverage_herglotzRieszKernel_smul (chebBoundary_integrable hn q hq)
    (tail_not_sphere hz)).differentiableAt

theorem tail_circleIntegrable_re {f:ℂ→ℂ} {c:ℂ} {r:ℝ}
    (hf:CircleIntegrable f c r) : CircleIntegrable (fun z=>(f z).re) c r := by
  rw [circleIntegrable_def,intervalIntegrable_iff] at hf ⊢
  exact Complex.reCLM.integrable_comp hf

theorem tail_circleIntegrable_im {f:ℂ→ℂ} {c:ℂ} {r:ℝ}
    (hf:CircleIntegrable f c r) : CircleIntegrable (fun z=>(f z).im) c r := by
  rw [circleIntegrable_def,intervalIntegrable_iff] at hf ⊢
  exact Complex.imCLM.integrable_comp hf

theorem tail_circleAverage_re {f:ℂ→ℂ} {c:ℂ} {r:ℝ}
    (hf:CircleIntegrable f c r) :
    (Real.circleAverage f c r).re=Real.circleAverage (fun z=>(f z).re) c r := by
  exact (Complex.reCLM.circleAverage_comp_comm hf).symm

theorem tail_circleAverage_im {f:ℂ→ℂ} {c:ℂ} {r:ℝ}
    (hf:CircleIntegrable f c r) :
    (Real.circleAverage f c r).im=Real.circleAverage (fun z=>(f z).im) c r := by
  exact (Complex.imCLM.circleAverage_comp_comm hf).symm

theorem tail_kernel_circleIntegrable {z:ℂ} (hz:‖z‖<1) :
    CircleIntegrable (herglotzRieszKernel 0 z) 0 1 :=
  (continuousOn_herglotzRieszKernel_sphere (tail_not_sphere hz)).circleIntegrable'

theorem tail_weighted_circleIntegrable {n : ℕ} (hn:0<n) (q:Fin (n+n)→ℝ)
    (hq:∀i,|q i|≤1) {z:ℂ} (hz:‖z‖<1) :
    CircleIntegrable (fun ζ=>herglotzRieszKernel 0 z ζ • chebBoundary n q ζ) 0 1 :=
  (chebBoundary_integrable hn q hq).continuousOn_smul
    (continuousOn_herglotzRieszKernel_sphere (tail_not_sphere hz))

theorem tail_circleKernel_re_nonneg {z ζ:ℂ} (hz:‖z‖<1)
    (hζ:ζ∈sphere (0:ℂ) |(1:ℝ)|) :
    0≤(herglotzRieszKernel 0 z ζ).re := by
  have he : ‖ζ‖=1 := by simpa [Metric.mem_sphere,dist_zero_right] using hζ
  rw [show (herglotzRieszKernel 0 z ζ).re = _root_.poissonKernel 0 z ζ by
    rw [poissonKernel_eq_re_herglotzRieszKernel]; rfl,poissonKernel_def,sub_zero,sub_zero,he]
  exact div_nonneg (by nlinarith [norm_nonneg z]) (sq_nonneg _)

theorem tail_circleKernel_re_mean {z:ℂ} (hz:‖z‖<1) :
    Real.circleAverage (fun ζ=>(herglotzRieszKernel 0 z ζ).re) 0 1=1 := by
  have hball : z∈Metric.ball (0:ℂ) 1 := by simpa [Metric.mem_ball,dist_zero_right] using hz
  have hf : DiffContOnCl ℂ (fun _:ℂ=>(1:ℂ)) (Metric.ball 0 1) :=
    by
      apply DifferentiableOn.diffContOnCl
      intro w hw
      exact differentiableWithinAt_const (1:ℂ)
  have h := hf.circleAverage_re_herglotzRieszKernel_smul hball
  have hk := tail_circleIntegrable_re (tail_kernel_circleIntegrable hz)
  have hki : CircleIntegrable
      (fun ζ:ℂ=>(herglotzRieszKernel 0 z ζ).re • (1:ℂ)) 0 1 := by
    rw [circleIntegrable_def,intervalIntegrable_iff] at hk ⊢
    change Integrable (fun θ:ℝ=>(herglotzRieszKernel 0 z (circleMap 0 1 θ)).re • (1:ℂ)) (volume.restrict (uIoc 0 (2*Real.pi)))
    simpa [Complex.real_smul] using Complex.ofRealCLM.integrable_comp hk
  have h' : Real.circleAverage (fun ζ:ℂ=>(herglotzRieszKernel 0 z ζ).re • (1:ℂ)) 0 1=(1:ℂ) := by
    have heq : (fun ζ:ℂ=>(herglotzRieszKernel 0 z ζ).re • (1:ℂ)) = ((Complex.re ∘ herglotzRieszKernel 0 z) • fun _ : ℂ=>(1:ℂ)) := by
      funext ζ
      rfl
    rw [heq]
    exact h
  have he := congrArg Complex.re h'
  rw [tail_circleAverage_re hki] at he
  simpa [Complex.real_smul] using he

theorem chebHerglotz_re_bound {n : ℕ} (hn:0<n) (q:Fin (n+n)→ℝ)
    (hq:∀i,|q i|≤1) {z:ℂ} (hz:‖z‖<1) :
    |(chebHerglotz n q z).re|≤1 := by
  let K : ℂ→ℝ := fun ζ=>(herglotzRieszKernel 0 z ζ).re
  let G : ℂ→ℂ := fun ζ=>herglotzRieszKernel 0 z ζ • chebBoundary n q ζ
  have hG : CircleIntegrable G 0 1 := tail_weighted_circleIntegrable hn q hq hz
  have hK : CircleIntegrable K 0 1 := tail_circleIntegrable_re (tail_kernel_circleIntegrable hz)
  have hGr := tail_circleIntegrable_re hG
  have hKavg : Real.circleAverage K 0 1=1 := tail_circleKernel_re_mean hz
  have hpt (ζ:ℂ) (hζ:ζ∈sphere (0:ℂ) |(1:ℝ)|) : -(K ζ)≤(G ζ).re ∧ (G ζ).re≤K ζ := by
    have hk : 0≤K ζ := tail_circleKernel_re_nonneg hz hζ
    have hq' := abs_le.mp (chebStep_abs hn q hq (chebWrap ζ))
    change -(K ζ) ≤ (herglotzRieszKernel 0 z ζ * (chebStep n q (chebWrap ζ):ℂ)).re ∧
      (herglotzRieszKernel 0 z ζ * (chebStep n q (chebWrap ζ):ℂ)).re ≤ K ζ
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    change -(K ζ) ≤ K ζ*chebStep n q (chebWrap ζ) ∧ K ζ*chebStep n q (chebWrap ζ)≤K ζ
    constructor
    · simpa using mul_le_mul_of_nonneg_left hq'.1 hk
    · simpa using mul_le_mul_of_nonneg_left hq'.2 hk
  have hup := Real.circleAverage_mono hGr hK (fun ζ hζ=>(hpt ζ hζ).2)
  have hlo := Real.circleAverage_mono hK.neg hGr (fun ζ hζ=>(hpt ζ hζ).1)
  have hneg : Real.circleAverage (-K) 0 1 = -(Real.circleAverage K 0 1) := by
    unfold Real.circleAverage
    simp [intervalIntegral.integral_neg,smul_neg]
  rw [hKavg] at hup
  rw [hneg,hKavg] at hlo
  unfold chebHerglotz
  rw [tail_circleAverage_re hG]
  exact abs_le.mpr ⟨hlo,hup⟩

theorem chebHerglotz_im_zero {n:ℕ} (hn:0<n) (q:Fin (n+n)→ℝ)
    (hq:∀i,|q i|≤1) : (chebHerglotz n q 0).im=0 := by
  have h0 : ‖(0:ℂ)‖<1 := by norm_num
  rw [chebHerglotz,tail_circleAverage_im (tail_weighted_circleIntegrable hn q hq h0)]
  apply Real.circleAverage_const_on_circle
  intro ζ hζ
  have hz : ζ≠0 := by
    have he : ‖ζ‖=1 := by simpa [Metric.mem_sphere,dist_zero_right] using hζ
    intro h; simp [h] at he
  simp [herglotzRieszKernel_def,hz,chebBoundary]

/-- Conjugate Poisson kernel at radius 1-h, avoiding unnecessary hyperbolic factors. -/
def chebDen (h s : ℝ) : ℝ := h^2+2*(1-h)*(1-Real.cos s)
def chebConj (h s : ℝ) : ℝ := 2*(1-h)*Real.sin s/chebDen h s

theorem chebDen_pos {h:ℝ} (hh:0<h) (hh1:h≤1) (s:ℝ) : 0<chebDen h s := by
  unfold chebDen
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hh) (mul_nonneg (by linarith) (sub_nonneg.mpr (Real.cos_le_one s)))

theorem tail_herglotz_im {h:ℝ} (hh:0<h) (hh1:h<1) (θ t:ℝ) :
    (herglotzRieszKernel 0 (circleMap 0 (1-h) θ) (circleMap 0 1 t)).im=
      -chebConj h (t-θ) := by
  have hn : ‖circleMap (0:ℂ) 1 t-circleMap (0:ℂ) (1-h) θ‖^2=chebDen h (t-θ) := by
    rw [norm_circleMap_sub_circleMap_sq]
    unfold chebDen
    ring
  rw [herglotzRieszKernel_def,sub_zero,sub_zero,Complex.div_im,Complex.normSq_eq_norm_sq,hn]
  simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,circleMap_zero_re,circleMap_zero_im,
    one_mul,chebConj,Real.sin_sub]
  field_simp [(chebDen_pos hh hh1.le (t-θ)).ne'] <;> ring

def chebV (n:ℕ) (q:Fin (n+n)→ℝ) (θ:ℝ) : ℝ :=
  (chebHerglotz n q (circleMap 0 (1-chebH n) θ)).im

theorem chebV_integral {n:ℕ} (hn:7≤n) (q:Fin (n+n)→ℝ) (hq:∀i,|q i|≤1) (θ:ℝ) :
    chebV n q θ=-(2*Real.pi)⁻¹*(∫ t in 0..2*Real.pi, chebStep n q t*chebConj (chebH n) (t-θ)) := by
  have hh := chebH_small hn
  have hz : ‖circleMap (0:ℂ) (1-chebH n) θ‖<1 := by
    rw [norm_circleMap_zero,abs_of_nonneg (by linarith [hh.2])]
    linarith [hh.1]
  unfold chebV chebHerglotz
  rw [tail_circleAverage_im (tail_weighted_circleIntegrable (by omega) q hq hz),
      Real.circleAverage_def,smul_eq_mul]
  have he : (∫ t in 0..2*Real.pi,
      (herglotzRieszKernel 0 (circleMap 0 (1-chebH n) θ) (circleMap 0 1 t) •
        chebBoundary n q (circleMap 0 1 t)).im)=
      ∫ t in 0..2*Real.pi, -(chebStep n q t*chebConj (chebH n) (t-θ)) := by
    rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*Real.pi),
      intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*Real.pi)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    change (herglotzRieszKernel 0 (circleMap 0 (1-chebH n) θ) (circleMap 0 1 t)*
      (chebStep n q (chebWrap (circleMap 0 1 t)):ℂ)).im=_
    rw [chebWrap_circle t ht,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add,
      tail_herglotz_im hh.1 (by linarith [hh.2])]
    ring
  rw [he,intervalIntegral.integral_neg]
  ring

end Erdos1968Tail
