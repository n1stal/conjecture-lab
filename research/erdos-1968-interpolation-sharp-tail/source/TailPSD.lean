module
public import TailPoissonSemigroup
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section
namespace Erdos1968Tail
open Set Filter MeasureTheory Finset
open scoped Classical BigOperators ENNReal Topology Convolution

/-- Bounded even nonnegative probability kernel, with its actual density. -/
structure TailKernelFacts (k:ℝ→ℝ) : Prop where
  continuous : Continuous k
  nonneg : ∀ x,0≤k x
  even : ∀ x,k (-x)=k x
  bounded : ∃ C:ℝ, ∀ x,k x≤C
  integrable : Integrable k
  mass : (∫ x,k x)=1

theorem poisson_facts {a:ℝ}(ha:0<a) : TailKernelFacts (poissonKernel a) :=
  ⟨pk_continuous ha,pk_nonneg ha,pk_even a,⟨_,pk_le ha⟩,poisson_integrable ha,poisson_mass ha⟩

theorem kernel_translate_integrable {k:ℝ→ℝ}(hk:TailKernelFacts k)(x:ℝ) :
    Integrable (fun y=>k (x-y)) := by
  have h := hk.integrable.comp_sub_right x
  convert h using 1
  funext y
  rw [←hk.even (y-x),neg_sub]

theorem kernel_translate_mass {k:ℝ→ℝ}(hk:TailKernelFacts k)(x:ℝ) :
    (∫ y,k (x-y))=1 := by
  calc
    _ = ∫ y,k (y-x) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y=>by
        change k (x-y)=k (y-x)
        rw [←hk.even (y-x),neg_sub]
    _ = 1 := by rw [integral_sub_right_eq_self,hk.mass]

theorem conv_integrand {k f:ℝ→ℝ}(hk:TailKernelFacts k)(hf:Integrable f)(x:ℝ) :
    Integrable (fun y=>k (x-y)*f y) := by
  obtain ⟨C,hC⟩:=hk.bounded
  apply hf.bdd_mul (c:=C) (hk.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  exact Eventually.of_forall fun y=>by
    change ‖k (x-y)‖≤C
    rw [Real.norm_eq_abs,abs_of_nonneg (hk.nonneg _)]
    exact hC _

theorem conv_integrable {k f:ℝ→ℝ}(hk:TailKernelFacts k)(hf:Integrable f) :
    Integrable (conv k f) := by
  have h := hk.integrable.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hf
  convert h using 1
  funext x
  exact (convolution_mul_swap (f:=k) (g:=f) (μ:=volume) (x:=x)).symm

theorem conv_nonneg {k f:ℝ→ℝ}(hk:TailKernelFacts k)(hf:∀ x,0≤f x)(x:ℝ) :
    0≤conv k f x := integral_nonneg fun y=>mul_nonneg (hk.nonneg _) (hf _)

theorem conv_one_bound {k f:ℝ→ℝ}(hk:TailKernelFacts k)(hf:Integrable f)
    (h0:∀ x,0≤f x)(h1:∀ x,f x≤1)(x:ℝ) : conv k f x≤1 := by
  rw [←kernel_translate_mass hk x]
  apply integral_mono (conv_integrand hk hf x) (kernel_translate_integrable hk x)
  intro y
  exact (mul_le_mul_of_nonneg_left (h1 y) (hk.nonneg _)).trans_eq (mul_one _)

theorem conv_add {k f g:ℝ→ℝ}(hk:TailKernelFacts k)(hf:Integrable f)(hg:Integrable g)(x:ℝ) :
    conv k (f+g) x=conv k f x+conv k g x := by
  unfold conv
  simp only [Pi.add_apply,mul_add]
  exact integral_add (conv_integrand hk hf x) (conv_integrand hk hg x)

theorem conv_const_mul {k f:ℝ→ℝ}(hk:TailKernelFacts k)(c x:ℝ) :
    conv k (fun y=>c*f y) x=c*conv k f x := by
  unfold conv
  simp_rw [show ∀y,k (x-y)*(c*f y)=c*(k (x-y)*f y) from fun y=>by ring,integral_const_mul]

private theorem inner_integrand_prod {k f g:ℝ→ℝ}(hk:TailKernelFacts k)
    (hf:Integrable f)(hg:Integrable g) :
    Integrable (fun p:ℝ×ℝ=>k (p.1-p.2)*(f p.2*g p.1)) ((volume:Measure ℝ).prod volume) := by
  obtain ⟨C,hC⟩:=hk.bounded
  have h := hg.mul_prod hf
  apply Integrable.bdd_mul (c:=C) (g:=fun p:ℝ×ℝ=>f p.2*g p.1)
  · simpa only [mul_comm] using h
  · exact (hk.continuous.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
  · exact Eventually.of_forall fun p=>by rw [Real.norm_eq_abs,abs_of_nonneg (hk.nonneg _)]; exact hC _

theorem innerConv_integrable {k f g:ℝ→ℝ}(hk:TailKernelFacts k)(hf:Integrable f)(hg:Integrable g) :
    Integrable (fun x=>conv k f x*g x) := by
  have h := (inner_integrand_prod hk hf hg).integral_prod_left
  convert h using 1
  funext x
  unfold conv
  rw [←integral_mul_const]
  apply integral_congr_ae
  exact Eventually.of_forall fun y=>by ring

theorem innerConv_eq_prod {k f g:ℝ→ℝ}(hk:TailKernelFacts k)(hf:Integrable f)(hg:Integrable g) :
    innerConv k f g=∫ p:ℝ×ℝ,k (p.1-p.2)*(f p.2*g p.1) ∂((volume:Measure ℝ).prod volume) := by
  rw [integral_prod _ (inner_integrand_prod hk hf hg)]
  unfold innerConv conv
  apply integral_congr_ae
  exact Eventually.of_forall fun x=>by
    change (∫ y,k (x-y)*f y)*g x=∫ y,k (x-y)*(f y*g x)
    rw [←integral_mul_const]
    apply integral_congr_ae
    exact Eventually.of_forall fun y=>by ring

theorem innerConv_symm {k f g:ℝ→ℝ}(hk:TailKernelFacts k)(hf:Integrable f)(hg:Integrable g) :
    innerConv k f g=innerConv k g f := by
  rw [innerConv_eq_prod hk hf hg,innerConv_eq_prod hk hg hf]
  calc
    _ = ∫ p:ℝ×ℝ,k (p.2-p.1)*(g p.1*f p.2) ∂((volume:Measure ℝ).prod volume) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun p=>by
        change k (p.1-p.2)*(f p.2*g p.1)=k (p.2-p.1)*(g p.1*f p.2)
        rw [←hk.even (p.2-p.1),neg_sub,mul_comm (g p.1) (f p.2)]
    _ = _ := integral_prod_swap (fun p:ℝ×ℝ=>k (p.1-p.2)*(g p.2*f p.1))

theorem innerConv_add_right {k f g h:ℝ→ℝ}(hk:TailKernelFacts k)
    (hf:Integrable f)(hg:Integrable g)(hh:Integrable h) :
    innerConv k f (g+h)=innerConv k f g+innerConv k f h := by
  unfold innerConv
  simp only [Pi.add_apply,mul_add]
  exact integral_add (innerConv_integrable hk hf hg) (innerConv_integrable hk hf hh)

theorem innerConv_const_mul_right {k f g:ℝ→ℝ}(c:ℝ) :
    innerConv k f (fun x=>c*g x)=c*innerConv k f g := by
  unfold innerConv
  simp_rw [show ∀x,conv k f x*(c*g x)=c*(conv k f x*g x) from fun x=>by ring,integral_const_mul]

/-- Fubini and the actual semigroup identify the iterated real Poisson operator. -/
theorem poisson_conv_iter {a b:ℝ}(ha:0<a)(hb:0<b){f:ℝ→ℝ}(hf:Integrable f)(x:ℝ) :
    conv (poissonKernel a) (conv (poissonKernel b) f) x=
      conv (poissonKernel (a+b)) f x := by
  have hkA:=poisson_facts ha
  have hkB:=poisson_facts hb
  let H : ℝ×ℝ→ℝ := fun p=>poissonKernel a (x-p.1)*(poissonKernel b (p.1-p.2)*f p.2)
  have hi : Integrable H ((volume:Measure ℝ).prod volume) := by
    have hm : Integrable (fun p:ℝ×ℝ=>poissonKernel a (x-p.1)*f p.2) ((volume:Measure ℝ).prod volume) :=
      (poisson_shift_integrable ha x).mul_prod hf
    apply Integrable.mono' (hm.norm.const_mul (1/(Real.pi*b)))
    · unfold H
      exact ((pk_continuous ha).comp (continuous_const.sub continuous_fst)).aestronglyMeasurable.mul
        (((pk_continuous hb).comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd)
    · exact Eventually.of_forall fun p=>by
        simp only [H,norm_mul,Real.norm_eq_abs]
        rw [abs_of_nonneg (pk_nonneg ha _),abs_of_nonneg (pk_nonneg hb _)]
        have h:=mul_le_mul_of_nonneg_right (pk_le hb (p.1-p.2)) (abs_nonneg (f p.2))
        have h':=mul_le_mul_of_nonneg_left h (pk_nonneg ha (x-p.1))
        nlinarith only [h']
  unfold conv
  calc
    _ = ∫ y,∫ z, H (y,z) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y=>by
        change poissonKernel a (x-y)*(∫ z,poissonKernel b (y-z)*f z) =
          ∫ z,poissonKernel a (x-y)*(poissonKernel b (y-z)*f z)
        rw [←integral_const_mul]
    _ = ∫ z,∫ y,H (y,z) := integral_integral_swap hi
    _ = ∫ z,poissonKernel (a+b) (x-z)*f z := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z=>by
        simp only [H,←mul_assoc]
        rw [integral_mul_const]
        rw [←poisson_semigroup_translate a b x z ha hb]
        rfl

/-- Positive semidefiniteness comes from the half-height square, not an
external positive-definiteness assumption. -/
theorem poisson_PSD {a:ℝ}(ha:0<a){f:ℝ→ℝ}(hf:Integrable f) :
    0≤ innerConv (poissonKernel a) f f := by
  let b:=a/2
  have hb:0<b:=by dsimp [b]; positivity
  have he : b+b=a:=by dsimp [b]; ring
  let g:=conv (poissonKernel b) f
  have hg : Integrable g:=conv_integrable (poisson_facts hb) hf
  have hgconv : conv (poissonKernel b) g=conv (poissonKernel a) f := by
    funext x
    rw [←he]
    exact poisson_conv_iter hb hb hf x
  have hi : innerConv (poissonKernel a) f f=innerConv (poissonKernel b) g f := by
    unfold innerConv
    rw [hgconv]
  rw [hi,innerConv_symm (poisson_facts hb) hg hf]
  exact integral_nonneg fun x=>by change 0≤g x*g x; exact mul_self_nonneg _

/-- The weighted positive-kernel inequality (a symmetric pointwise square). -/
theorem innerConv_weighted_le {k b f:ℝ→ℝ}(hk:TailKernelFacts k)
    (hb:Integrable b)(hf:Integrable f)(hb0:∀ x,0<b x)
    (hv:Integrable (fun x=>f x^2/b x)) :
    innerConv k f f ≤ innerConv k b (fun x=>f x^2/b x) := by
  let v : ℝ→ℝ:=fun x=>f x^2/b x
  have h1 := inner_integrand_prod hk hf hf
  have h2 := inner_integrand_prod hk hb hv
  have h3 := inner_integrand_prod hk hv hb
  have hpoint (p:ℝ×ℝ) : 2*(f p.2*f p.1)≤b p.2*v p.1+v p.2*b p.1 := by
    have h:=sq_nonneg (f p.1*b p.2-f p.2*b p.1)
    dsimp [v]
    have he : b p.2*(f p.1^2/b p.1)+(f p.2^2/b p.2)*b p.1 =
        ((f p.1*b p.2)^2+(f p.2*b p.1)^2)/(b p.1*b p.2) := by
      field_simp [(hb0 p.1).ne',(hb0 p.2).ne'] <;> ring
    rw [he]
    apply (le_div_iff₀ (mul_pos (hb0 p.1) (hb0 p.2))).2
    nlinarith only [h]
  have h := integral_mono (h1.const_mul 2) (h2.add h3) (fun p=>by
    change 2*(k (p.1-p.2)*(f p.2*f p.1)) ≤
      k (p.1-p.2)*(b p.2*v p.1)+k (p.1-p.2)*(v p.2*b p.1)
    have hp:=mul_le_mul_of_nonneg_left (hpoint p) (hk.nonneg (p.1-p.2))
    linarith only [hp])
  change (∫ p:ℝ×ℝ,2*(k (p.1-p.2)*(f p.2*f p.1)) ∂((volume:Measure ℝ).prod volume)) ≤
    ∫ p:ℝ×ℝ,k (p.1-p.2)*(b p.2*v p.1)+k (p.1-p.2)*(v p.2*b p.1)
      ∂((volume:Measure ℝ).prod volume) at h
  rw [integral_const_mul,integral_add h2 h3,←innerConv_eq_prod hk hf hf,
    ←innerConv_eq_prod hk hb hv,←innerConv_eq_prod hk hv hb,
    innerConv_symm hk hv hb] at h
  change innerConv k f f≤ innerConv k b v
  linarith

theorem innerConv_add_left {k f g h:ℝ→ℝ}(hk:TailKernelFacts k)
    (hf:Integrable f)(hg:Integrable g)(hh:Integrable h) :
    innerConv k (f+g) h=innerConv k f h+innerConv k g h := by
  rw [innerConv_symm hk (hf.add hg) hh,innerConv_add_right hk hh hf hg,
    innerConv_symm hk hh hf,innerConv_symm hk hh hg]

theorem innerConv_const_mul_left {k f g:ℝ→ℝ}(hk:TailKernelFacts k)
    (hf:Integrable f)(hg:Integrable g)(c:ℝ) :
    innerConv k (fun x=>c*f x) g=c*innerConv k f g := by
  rw [innerConv_symm hk (hf.const_mul c) hg,innerConv_const_mul_right,innerConv_symm hk hg hf]

/-- Schwarz consequence of integral PSD with an upper bound for the second
diagonal. The proof is the one-dimensional quadratic test. -/
theorem innerConv_schwarz {k f g:ℝ→ℝ}(hk:TailKernelFacts k)
    (hPSD : ∀ u:ℝ→ℝ, Integrable u→0≤ innerConv k u u)
    (hf:Integrable f)(hg:Integrable g){D:ℝ}(hD:0<D)
    (hdiag:innerConv k g g≤D) :
    (innerConv k f g)^2/D≤ innerConv k f f := by
  let c:= -(innerConv k f g)/D
  let u:=f+(fun x=>c*g x)
  have hcg:Integrable (fun x=>c*g x):=hg.const_mul c
  have hu:Integrable u:=hf.add hcg
  have hq:=hPSD u hu
  have he : innerConv k u u= innerConv k f f+2*c*innerConv k f g+c^2*innerConv k g g := by
    dsimp [u]
    rw [innerConv_add_left hk hf hcg hu,innerConv_add_right hk hf hf hcg,
      innerConv_add_right hk hcg hf hcg,innerConv_const_mul_right (k:=k) (f:=f) (g:=g) c,
      innerConv_const_mul_left hk hg hf c,innerConv_const_mul_left hk hg hcg c,
      innerConv_const_mul_right (k:=k) (f:=g) (g:=g) c,innerConv_symm hk hg hf]
    ring
  rw [he] at hq
  have hmul:=mul_le_mul_of_nonneg_left hdiag (sq_nonneg c)
  have h : 0≤ innerConv k f f+2*c*innerConv k f g+c^2*D:=by linarith
  have heq : innerConv k f f+2*c*innerConv k f g+c^2*D =
      innerConv k f f-(innerConv k f g)^2/D := by
    dsimp [c]
    field_simp [hD.ne'] <;> ring
  rw [heq] at h
  linarith

end Erdos1968Tail
