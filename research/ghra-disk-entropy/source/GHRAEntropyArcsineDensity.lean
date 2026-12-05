module
public import GHRAEntropyTestBase
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
noncomputable section
namespace GHRAOne
open MeasureTheory Filter Set
open scoped BigOperators Classical ENNReal Topology

/-- The actual arcsine density on the open support; the endpoints are null. -/
def entropyArcDensity (a t : ℝ) : ℝ≥0∞ :=
  if |t|<a then ENNReal.ofReal (1/(Real.pi*Real.sqrt (a^2-t^2))) else 0

theorem entropyArcDensity_measurable : Measurable (fun p : ℝ×ℝ => entropyArcDensity p.1 p.2) := by
  unfold entropyArcDensity
  exact Measurable.ite (measurableSet_lt (by fun_prop : Measurable (fun p : ℝ×ℝ => |p.2|)) measurable_fst) (by fun_prop) measurable_const

private theorem entropy_cos_image (a : ℝ) (ha : 0<a) :
    (fun θ:ℝ=>a*Real.cos θ) '' Ioo 0 Real.pi = Ioo (-a) a := by
  ext t
  constructor
  · rintro ⟨θ,hθ,rfl⟩
    have hlo : -1<Real.cos θ := by
      simpa using Real.strictAntiOn_cos ⟨hθ.1.le,hθ.2.le⟩ ⟨Real.pi_pos.le,le_rfl⟩ hθ.2
    have hup : Real.cos θ<1 := by
      simpa using Real.strictAntiOn_cos ⟨le_rfl,Real.pi_pos.le⟩ ⟨hθ.1.le,hθ.2.le⟩ hθ.1
    exact ⟨by linarith [mul_lt_mul_of_pos_left hlo ha],by linarith [mul_lt_mul_of_pos_left hup ha]⟩
  · intro ht
    have hlo : -1<t/a := (lt_div_iff₀ ha).2 (by simpa using ht.1)
    have hup : t/a<1 := (div_lt_iff₀ ha).2 (by simpa using ht.2)
    refine ⟨Real.arccos (t/a),⟨Real.arccos_pos.2 hup,Real.arccos_lt_pi.2 hlo⟩,?_⟩
    change a*Real.cos (Real.arccos (t/a))=t
    rw [Real.cos_arccos hlo.le hup.le]
    rw [←mul_div_assoc]
    exact mul_div_cancel_left₀ t ha.ne'

private theorem entropy_angle_lintegral_half (H : ℝ→ℝ≥0∞) (a : ℝ) :
    (∫⁻ θ in Icc 0 (2*Real.pi), H (a*Real.cos θ)) =
      2*(∫⁻ θ in Ioo 0 Real.pi, H (a*Real.cos θ)) := by
  let f : ℝ→ℝ := fun θ=>2*Real.pi-θ
  have hf : ∀ θ∈Ioo (0:ℝ) Real.pi, HasDerivWithinAt f (-1) (Ioo 0 Real.pi) θ := by
    intro θ hθ
    convert ((hasDerivAt_const θ (2*Real.pi)).sub (hasDerivAt_id θ)).hasDerivWithinAt (s := Ioo (0:ℝ) Real.pi) using 1 <;> simp [f,Pi.sub_apply,id]
    funext z
    rfl
  have hj : InjOn f (Ioo (0:ℝ) Real.pi) := by
    intro x _ y _ hxy
    dsimp [f] at hxy
    linarith
  have him : f '' Ioo (0:ℝ) Real.pi=Ioo Real.pi (2*Real.pi) := by
    ext x
    constructor
    · rintro ⟨θ,hθ,rfl⟩
      dsimp [f]
      exact ⟨by linarith [hθ.2],by linarith [hθ.1]⟩
    · intro hx
      refine ⟨2*Real.pi-x,⟨by linarith [hx.2],by linarith [hx.1]⟩,?_⟩
      dsimp [f]
      ring
  have hswap := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hf hj
    (fun θ=>H (a*Real.cos θ))
  rw [him] at hswap
  simp only [f,abs_neg,abs_one,ENNReal.ofReal_one,one_mul,Real.cos_two_pi_sub] at hswap
  rw [← restrict_Ioc_eq_restrict_Icc,←Ioc_union_Ioc_eq_Ioc Real.pi_pos.le
    (show Real.pi≤2*Real.pi by linarith [Real.pi_pos]),
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
  rw [←restrict_Ioo_eq_restrict_Ioc,←restrict_Ioo_eq_restrict_Ioc,hswap,two_mul]

/-- Change of variables gives the arcsine law without any weighted equilibrium premise. -/
theorem entropy_arcsine_lintegral (a : ℝ) (ha : 0<a) (H : ℝ→ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ t,H t ∂arcsineMeasure a) = ∫⁻ t,entropyArcDensity a t*H t := by
  let f : ℝ→ℝ := fun θ=>a*Real.cos θ
  have hf : ∀ θ∈Ioo (0:ℝ) Real.pi, HasDerivWithinAt f (-a*Real.sin θ) (Ioo 0 Real.pi) θ := by
    intro θ hθ
    convert ((Real.hasDerivAt_cos θ).const_mul a).hasDerivWithinAt using 1 <;> ring
  have hj : InjOn f (Ioo (0:ℝ) Real.pi) := by
    intro θ hθ φ hφ he
    apply Real.strictAntiOn_cos.injOn ⟨hθ.1.le,hθ.2.le⟩ ⟨hφ.1.le,hφ.2.le⟩
    exact mul_left_cancel₀ ha.ne' he
  have hJ := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hf hj
    (fun t=>entropyArcDensity a t*H t)
  rw [entropy_cos_image a ha] at hJ
  have hrhs : (∫⁻ t,entropyArcDensity a t*H t) =
      ∫⁻ t in Ioo (-a) a, entropyArcDensity a t*H t := by
    rw [←lintegral_indicator measurableSet_Ioo]
    apply lintegral_congr
    intro t
    by_cases ht : t∈Ioo (-a) a
    · simp [ht]
    · have hn : ¬ |t|<a := fun h=>ht (abs_lt.mp h)
      simp [ht,entropyArcDensity,hn]
  rw [hrhs,hJ]
  have hpt : ∀ θ∈Ioo (0:ℝ) Real.pi,
      ENNReal.ofReal |-a*Real.sin θ| * (entropyArcDensity a (f θ)*H (f θ)) =
        ENNReal.ofReal (1/Real.pi)*H (f θ) := by
    intro θ hθ
    have hs : 0<Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hp : 0<a*Real.sin θ := mul_pos ha hs
    have ht : |f θ|<a := abs_lt.mpr (by
      have hmem : f θ∈f '' Ioo (0:ℝ) Real.pi := ⟨θ,hθ,rfl⟩
      rw [entropy_cos_image a ha] at hmem
      exact hmem)
    have hsq : a^2-(f θ)^2=(a*Real.sin θ)^2 := by
      dsimp [f]
      nlinarith [Real.sin_sq_add_cos_sq θ,congrArg (fun t=>a^2*t) (Real.sin_sq_add_cos_sq θ)]
    have hsqrt : Real.sqrt (a^2-(f θ)^2)=a*Real.sin θ := by
      rw [hsq,Real.sqrt_sq_eq_abs,abs_of_pos hp]
    rw [entropyArcDensity,if_pos ht,hsqrt,show |-a*Real.sin θ|=a*Real.sin θ by
      rw [neg_mul,abs_neg,abs_of_pos hp],←mul_assoc,←ENNReal.ofReal_mul hp.le]
    congr 1
    field_simp [Real.pi_ne_zero,ha.ne',hs.ne'] <;> ring
  have hchange : (∫⁻ θ in Ioo (0:ℝ) Real.pi,
      ENNReal.ofReal |-a*Real.sin θ| *(entropyArcDensity a (f θ)*H (f θ))) =
      ∫⁻ θ in Ioo (0:ℝ) Real.pi, ENNReal.ofReal (1/Real.pi)*H (f θ) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    exact hpt θ hθ
  have hmf : Measurable f := (continuous_const.mul Real.continuous_cos).measurable
  have hHf : Measurable (fun θ=>H (f θ)) := hH.comp hmf
  rw [hchange,lintegral_const_mul _ hHf]
  rw [arcsineMeasure,lintegral_map hH hmf,
    angleMeasure,lintegral_smul_measure,entropy_angle_lintegral_half,smul_eq_mul,←mul_assoc]
  dsimp [f]
  congr 1
  rw [show (2:ℝ≥0∞)=ENNReal.ofReal (2:ℝ) by norm_num,←ENNReal.ofReal_mul (by positivity : 0≤1/(2*Real.pi))]
  congr 1
  field_simp [Real.pi_ne_zero]

end GHRAOne
