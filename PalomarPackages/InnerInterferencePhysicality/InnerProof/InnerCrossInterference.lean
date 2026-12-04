module

/- Actual convolution identity, derived directly from ordinary Fourier inversion
and Fubini followed by two one-dimensional affine substitutions.
No interference formula is assumed. Source-only, uncompiled. -/
public import InnerProof.InnerWigner

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

noncomputable section
open MeasureTheory Set Function Filter
open scoped ContDiff FourierTransform

namespace InnerInterference

def convolution (F G : Phase → ℂ) (z : Phase) : ℂ :=
  ∫ w : Phase, F w * G (z-w)

theorem W_conv_integrable (f g h k : Wave) (z : Phase) :
    Integrable (fun w : Phase => W f g w * W h k (z-w)) := by
  obtain ⟨C,hC⟩ := W_bounded h k
  apply (W_integrable f g).mul_bdd
  · exact ((W_measurable h k).comp_measurable (by fun_prop)).aestronglyMeasurable
  · exact Eventually.of_forall (fun w => hC (z-w))

/-- Direct scalar product identity. The inner Fourier inverse is an actual
Lebesgue integral, and the Fubini interchange uses only product L¹. -/
theorem inverse_product_direct (K L : ℝ→ℂ)
    (hK : Integrable (𝓕⁻ K)) (hL : Integrable L)
    (hinv : 𝓕 (𝓕⁻ K) = K) (q : ℝ) :
    (∫ v : ℝ, (𝓕⁻ K) v * (𝓕⁻ L) (q-v)) =
      ∫ y : ℝ, phaseExp (tau*y*q)*K y*L y := by
  let A := 𝓕⁻ K
  let H : ℝ → ℝ → ℂ := fun v y => phaseExp (tau*y*(q-v))*(A v*L y)
  have hHL : Integrable (Function.uncurry H)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    apply (hK.mul_prod hL).bdd_mul (c:=1)
    · exact (phaseExp_continuous.comp (by fun_prop)).aestronglyMeasurable
    · exact Eventually.of_forall (fun _ => by simp)
  calc
    _ = ∫ v : ℝ, ∫ y : ℝ, H v y := by
      apply integral_congr_ae
      filter_upwards with v
      rw [fourier_plus L (q-v),← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      unfold H A
      ring
    _ = ∫ y : ℝ, ∫ v : ℝ, H v y := integral_integral_swap hHL
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      have hpoint : ∀ v : ℝ, H v y =
          (phaseExp (tau*y*q)*L y)*(phaseExp (-(tau*v*y))*A v) := by
        intro v
        unfold H
        have he : tau*y*(q-v)=tau*y*q+ -(tau*v*y) := by ring
        rw [he,phaseExp_add]
        ring
      simp_rw [hpoint]
      rw [integral_const_mul,← fourier_minus]
      change phaseExp (tau*y*q)*L y*(𝓕 (𝓕⁻ K)) y=_
      rw [hinv]
      ring

theorem momentum_convolution (f g h k : Wave) (u x p : ℝ) :
    (∫ v : ℝ, W f g (u,v) * W h k (x-u,p-v)) =
      (tau:ℂ)⁻¹ * ∫ y : ℝ, phaseExp (p*y) *
        jointKernel f g (u,y) * jointKernel h k (x-u,y) := by
  let K : ℝ → ℂ := fun y => jointKernel f g (u,y)
  let L : ℝ → ℂ := fun y => jointKernel h k (x-u,y)
  let A := 𝓕⁻ K
  let B := 𝓕⁻ L
  let H : ℝ → ℂ := fun v => A v * B (p/tau-v)
  have ht : (tau:ℂ) ≠ 0 := by exact_mod_cast tau_pos.ne'
  have hK : Integrable A :=
    fibre_fourierInv_integrable (jointKernel_smooth f g) (kernel_compact f g) u
  have hL : Integrable L :=
    fibre_integrable (jointKernel_smooth h k).continuous (kernel_compact h k) (x-u)
  have hinv : 𝓕 A=K :=
    fibre_inverse_eq (jointKernel_smooth f g) (kernel_compact f g) u
  calc
    _ = ((tau:ℂ)⁻¹)^2 * ∫ v : ℝ, H (v/tau) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with v
      rw [W_fourier_fibre,W_fourier_fibre]
      have he : (p-v)/tau=p/tau-v/tau := sub_div p v tau
      rw [he]
      unfold H A B K L
      ring
    _ = (tau:ℂ)⁻¹ * ∫ v : ℝ, H v := by
      rw [integral_div_tau,← mul_assoc]
      field_simp
    _ = (tau:ℂ)⁻¹ * ∫ y : ℝ, phaseExp (tau*y*(p/tau))*K y*L y := by
      exact congrArg (fun z : ℂ => (tau:ℂ)⁻¹*z)
        (inverse_product_direct K L hK hL hinv (p/tau))
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards with y
      have he : tau*y*(p/tau)=p*y := by field_simp [tau_pos.ne']
      rw [he]

/-- Product-preserving change (u,y) -> (u+y/2,u-y/2).
The absolute Jacobian is proved here by two 1D substitutions. -/
theorem shear_factor (A B : ℝ → ℂ) (hA : Continuous A) (hB : Continuous B)
    (cA : HasCompactSupport A) (cB : HasCompactSupport B) :
    (∫ u : ℝ, ∫ y : ℝ, A (u+y/2)*B (u-y/2)) =
      (∫ s : ℝ, A s)*(∫ t : ℝ, B t) := by
  have hcompact : HasCompactSupport (fun z : Phase => A z.2*B (2*z.1-z.2)) := by
    obtain ⟨R,hR,hr⟩ := compact_radius A cA
    obtain ⟨S,hS,hs⟩ := compact_radius B cB
    apply compact_of_radius _ (R+S)
    intro z hz
    by_contra hn
    have hs' : |z.2| ≤ R := by
      by_contra! hh
      exact hn (by rw [hr _ (by simpa [Real.norm_eq_abs] using hh),zero_mul])
    have ht' : |2*z.1-z.2| ≤ S := by
      by_contra! hh
      exact hn (by rw [hs _ (by simpa [Real.norm_eq_abs] using hh),mul_zero])
    rcases abs_le.mp hs' with ⟨hs0,hs1⟩
    rcases abs_le.mp ht' with ⟨ht0,ht1⟩
    have hu : |z.1| ≤ R+S := abs_le.mpr ⟨by linarith,by linarith⟩
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at hz
    exact not_lt_of_ge (max_le hu (hs'.trans (by linarith))) hz
  have hs : ∀ u : ℝ,
      (∫ y : ℝ, A (u+y/2)*B (u-y/2)) =
        2*(∫ s : ℝ, A s*B (2*u-s)) := by
    intro u
    let G : ℝ → ℂ := fun s => A s*B (2*u-s)
    calc
      _ = ∫ y : ℝ, G ((1/2:ℝ)*y+u) := by
        apply integral_congr_ae
        filter_upwards with y
        unfold G
        have h1 : (1/2:ℝ)*y+u=u+y/2 := by ring
        have h2 : 2*u-((1/2:ℝ)*y+u)=u-y/2 := by ring
        rw [h2,h1]
      _ = _ := by rw [integral_affine]; norm_num [G]
  have ht : ∀ s : ℝ, (∫ u : ℝ, A s*B (2*u-s)) =
      (1/2:ℂ)*(A s*(∫ t : ℝ, B t)) := by
    intro s
    rw [integral_const_mul]
    have hh := integral_affine B 2 (-s)
    simp only [sub_eq_add_neg] at *
    rw [hh]
    norm_num <;> ring
  calc
    _ = 2*(∫ u : ℝ, ∫ s : ℝ, A s*B (2*u-s)) := by
      simp_rw [hs]
      rw [integral_const_mul]
    _ = 2*(∫ s : ℝ, ∫ u : ℝ, A s*B (2*u-s)) := by
      congr 1
      exact integral_integral_swap_of_hasCompactSupport
        ((hA.comp continuous_snd).mul (hB.comp (by fun_prop))) hcompact
    _ = _ := by
      simp_rw [ht]
      rw [integral_const_mul,integral_mul_const]
      ring

def osc (f g : Wave) (x p s : ℝ) : ℂ :=
  phaseExp (p*s)*f s*g (x-s)

theorem osc_continuous (f g : Wave) (x p : ℝ) : Continuous (osc f g x p) := by
  unfold osc
  exact ((phaseExp_continuous.comp (by fun_prop)).mul f.smooth.continuous).mul
    (g.smooth.continuous.comp (by fun_prop))

theorem osc_compact (f g : Wave) (x p : ℝ) :
    HasCompactSupport (osc f g x p) := by
  unfold osc
  apply HasCompactSupport.mul_right
  exact f.compact.mul_left

theorem phase_product (s t : ℝ) :
    phaseExp s*phaseExp t=phaseExp (s+t) := (phaseExp_add _ _).symm

theorem W_midpoint (f g : Wave) (x p : ℝ) :
    W f g (x/2,p/2) =
      (2*(tau:ℂ)⁻¹) * phaseExp (-(p*x/2)) * ∫ s : ℝ, osc f g x p s := by
  rw [W_raw]
  let A := osc f g x p
  have hPoint : ∀ y : ℝ,
      phaseExp (p/2*y)*f (x/2+y/2)*g (x/2-y/2) =
        phaseExp (-(p*x/2))*A ((1/2:ℝ)*y+x/2) := by
    intro y
    unfold A osc
    have h1 : (1/2:ℝ)*y+x/2=x/2+y/2 := by ring
    have h2 : x-((1/2:ℝ)*y+x/2)=x/2-y/2 := by ring
    rw [h2,h1]
    calc
      _ = phaseExp (-(p*x/2)+p*(x/2+y/2))*f (x/2+y/2)*g (x/2-y/2) := by
        congr 2 <;> ring
      _ = _ := by rw [phaseExp_add]; ring
  simp_rw [hPoint]
  rw [integral_const_mul,integral_affine]
  norm_num <;> ring

theorem W_cross_convolution (f g h k : Wave) (z : Phase) :
    convolution (W f g) (W h k) z =
      (tau:ℂ)/4 * W h g (z.1/2,z.2/2) * W f k (z.1/2,z.2/2) := by
  rcases z with ⟨x,p⟩
  let A := osc f k x p
  let B := osc g h x (-p)
  have hI := W_conv_integrable f g h k (x,p)
  have ht : (tau:ℂ) ≠ 0 := by exact_mod_cast tau_pos.ne'
  have hfun : ∀ u y : ℝ,
      phaseExp (p*y)*jointKernel f g (u,y)*jointKernel h k (x-u,y) =
        A (u+y/2)*B (u-y/2) := by
    intro u y
    unfold A B osc jointKernel
    have he : p*(u+y/2)+(-p)*(u-y/2)=p*y := by ring
    rw [← he,phaseExp_add]
    have ha : x-u+y/2=x-(u-y/2) := by ring
    have hb : x-u-y/2=x-(u+y/2) := by ring
    rw [ha,hb]
    ring
  calc
    _ = ∫ u : ℝ, ∫ v : ℝ, W f g (u,v)*W h k (x-u,p-v) := by
      unfold convolution
      rw [Measure.volume_eq_prod,integral_prod]
      · rfl
      · rw [← Measure.volume_eq_prod]
        exact hI
    _ = (tau:ℂ)⁻¹ * ∫ u : ℝ, ∫ y : ℝ, A (u+y/2)*B (u-y/2) := by
      simp_rw [momentum_convolution,hfun]
      rw [integral_const_mul]
    _ = (tau:ℂ)⁻¹ * ((∫ s : ℝ, A s)*(∫ t : ℝ, B t)) := by
      rw [shear_factor A B (osc_continuous _ _ _ _) (osc_continuous _ _ _ _)
        (osc_compact _ _ _ _) (osc_compact _ _ _ _)]
    _ = _ := by
      have href : W h g (x/2,p/2)=W g h (x/2,(-p)/2) := by
        have hm : (-p)/2=-(p/2) := by ring
        rw [hm,W_reflect]
      rw [href,W_midpoint,W_midpoint]
      change _ = _ * ((2*(tau:ℂ)⁻¹)*phaseExp (-((-p)*x/2))*∫ y : ℝ, B y) *
        ((2*(tau:ℂ)⁻¹)*phaseExp (-(p*x/2))*∫ y : ℝ, A y)
      have hphase : phaseExp (-((-p)*x/2))*phaseExp (-(p*x/2)) = 1 := by
        rw [phase_product]
        have hz : -((-p)*x/2)+ -(p*x/2)=0 := by ring
        rw [hz,phaseExp_zero]
      have hh :
          (tau:ℂ)/4 *
            ((2*(tau:ℂ)⁻¹)*phaseExp (-((-p)*x/2))*∫ y : ℝ, B y) *
            ((2*(tau:ℂ)⁻¹)*phaseExp (-(p*x/2))*∫ y : ℝ, A y) =
          (tau:ℂ)⁻¹ * (phaseExp (-((-p)*x/2))*phaseExp (-(p*x/2))) *
            ((∫ s : ℝ,A s)*(∫ t : ℝ,B t)) := by
        field_simp <;> ring
      rw [hh,hphase,mul_one]

end InnerInterference
