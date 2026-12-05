module
public import UniCesaroBumpBase
public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.Analysis.PSeries

@[expose] public section
noncomputable section
set_option maxHeartbeats 650000
namespace Erdos1991Cesaro.Uniform
open Set Filter MeasureTheory Function
open scoped BigOperators Classical Topology ContDiff FourierTransform SchwartzMap

/-- Actual compactly supported modulated and dilated bump for the native Poisson theorem. -/
def modBumpFun {a : ℝ} (w : SmoothBump a) (h v x : ℝ) : ℂ :=
  (h:ℂ)*(w.w (h*x):ℂ)*Complex.exp (↑(Real.pi*v*(h*x))*Complex.I)

theorem modBump_compact {a : ℝ} (w : SmoothBump a) {h : ℝ}
    (hh : 0 < h) (v : ℝ) : HasCompactSupport (modBumpFun w h v) := by
  have hc : HasCompactSupport (fun x : ℝ => (w.w (h*x):ℂ)) := by
    simpa [smul_eq_mul] using w.complexCompact.comp_smul hh.ne'
  change HasCompactSupport ((fun _ : ℝ => (h:ℂ)) *
    (fun x : ℝ => (w.w (h*x):ℂ)) *
    (fun x : ℝ => Complex.exp (↑(Real.pi*v*(h*x))*Complex.I)))
  exact hc.mul_left.mul_right

theorem modBump_smooth {a : ℝ} (w : SmoothBump a) (h v : ℝ) :
    ContDiff ℝ ∞ (modBumpFun w h v) := by
  unfold modBumpFun
  have hmul : ContDiff ℝ ∞ (fun x : ℝ => h*x) := by fun_prop
  have hw : ContDiff ℝ ∞ (fun x : ℝ => (w.w (h*x):ℂ)) := w.complexSmooth.comp hmul
  have he : ContDiff ℝ ∞ (fun x : ℝ => Complex.exp (↑(Real.pi*v*(h*x))*Complex.I)) := by
    apply (Complex.contDiff_exp (𝕜:=ℝ)).comp
    have hreal : ContDiff ℝ ∞ (fun x : ℝ => Real.pi*v*(h*x)) := by fun_prop
    exact (Complex.ofRealCLM.contDiff.comp hreal).mul contDiff_const
  exact (contDiff_const.mul hw).mul he

def modBumpSchwartz {a : ℝ} (w : SmoothBump a) {h : ℝ} (hh : 0 < h)
    (v : ℝ) : 𝓢(ℝ,ℂ) :=
  (modBump_compact w hh v).toSchwartzMap (modBump_smooth w h v)

@[simp] theorem modBumpSchwartz_apply {a : ℝ} (w : SmoothBump a) {h : ℝ}
    (hh : 0 < h) (v x : ℝ) : modBumpSchwartz w hh v x = modBumpFun w h v x := rfl

/-- Fourier transform of the literal modulated/dilated bump. -/
theorem modBump_fourier {a : ℝ} (w : SmoothBump a) {h : ℝ}
    (hh : 0 < h) (v y : ℝ) :
    (𝓕 (modBumpSchwartz w hh v)) y = bumpHat w (2*y/h-v) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul, bumpHat_integral]
  let g : ℝ → ℂ := fun t => (w.w t:ℂ)*Complex.exp
    (↑(-Real.pi*(2*y/h-v)*t)*Complex.I)
  have he : ∀ x : ℝ,
      Complex.exp (↑(-2*Real.pi*x*y)*Complex.I) •
        modBumpSchwartz w hh v x = (h:ℂ)*g (h*x) := by
    intro x
    simp only [modBumpSchwartz_apply, modBumpFun, smul_eq_mul, g]
    calc
      _ = (h:ℂ)*(w.w (h*x):ℂ)*
          (Complex.exp (↑(-2*Real.pi*x*y)*Complex.I) *
            Complex.exp (↑(Real.pi*v*(h*x))*Complex.I)) := by ring
      _ = _ := by
        rw [← Complex.exp_add]
        have hexp : (↑(-2*Real.pi*x*y):ℂ)*Complex.I +
              (↑(Real.pi*v*(h*x)):ℂ)*Complex.I =
            (↑(-Real.pi*(2*y/h-v)*(h*x)):ℂ)*Complex.I := by
          push_cast
          field_simp [hh.ne'] <;> ring
        rw [hexp]
        ring
  simp_rw [he, integral_const_mul]
  rw [Measure.integral_comp_mul_left g h]
  simp only [abs_of_pos (inv_pos.mpr hh), Complex.real_smul]
  rw [← mul_assoc]
  rw [← Complex.ofReal_mul, mul_inv_cancel₀ hh.ne', Complex.ofReal_one, one_mul]

/-- Exact Poisson identity with any positive lattice mesh, including translations. -/
theorem bumpPoisson_scaled {a : ℝ} (w : SmoothBump a) {h : ℝ} (hh : 0 < h)
    (v s : ℝ) :
    (∑' j : ℤ, (h:ℂ)*(w.w (h*(s+(j:ℝ))):ℂ)*
      Complex.exp (↑(Real.pi*v*(h*(s+(j:ℝ))))*Complex.I)) =
    ∑' ℓ : ℤ, bumpHat w (2*(ℓ:ℝ)/h-v)*
      Complex.exp (↑(2*Real.pi*(ℓ:ℝ)*s)*Complex.I) := by
  have hp := SchwartzMap.tsum_eq_tsum_fourier (modBumpSchwartz w hh v) s
  simp_rw [modBumpSchwartz_apply, modBumpFun, modBump_fourier] at hp
  convert hp using 1
  apply tsum_congr
  intro i
  rw [fourier_coe_apply]
  congr 2
  push_cast
  ring

/-- Literal alias identity (integer index reversed, using the even transform). -/
theorem bumpAlias {a : ℝ} (w : SmoothBump a) (v s : ℝ) :
    (∑' j : ℤ, (w.w (s-(j:ℝ)):ℂ)*
      Complex.exp (↑(Real.pi*v*(s-(j:ℝ)))*Complex.I)) =
    ∑' ℓ : ℤ, bumpHat w (v+2*(ℓ:ℝ))*
      Complex.exp (↑(-2*Real.pi*(ℓ:ℝ)*s)*Complex.I) := by
  rw [← (Equiv.neg ℤ).tsum_eq]
  simp only [Equiv.neg_apply, Int.cast_neg, sub_neg_eq_add]
  have hs := bumpPoisson_scaled w (h:=1) zero_lt_one v s
  simp only [Complex.ofReal_one, one_mul, div_one] at hs
  rw [hs, ← (Equiv.neg ℤ).tsum_eq]
  apply tsum_congr
  intro i
  simp only [Equiv.neg_apply, Int.cast_neg]
  rw [show 2*(-(i:ℝ))-v = -(v+2*(i:ℝ)) by ring, bumpHat_even]
  congr 2
  push_cast
  ring

/-- Uniform weighted polynomial decay of the actual bump transform. -/
theorem bumpHat_weight_decay {a : ℝ} (w : SmoothBump a) (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u, (1+|u|)^p * ‖bumpHat w u‖ ≤ C := by
  obtain ⟨C,hC,hCd⟩ := (bumpHatSchwartz w).decay p 0
  obtain ⟨B,hB,hBd⟩ := (bumpHatSchwartz w).decay 0 0
  simp only [Real.norm_eq_abs, norm_iteratedFDeriv_zero, bumpHatSchwartz_apply,
    pow_zero, one_mul] at hCd hBd
  refine ⟨2^p*(C+B),by positivity,?_⟩
  intro u
  by_cases hu : |u| ≤ 1
  · calc
      _ ≤ (2:ℝ)^p*‖bumpHat w u‖ := by
        gcongr
        linarith
      _ ≤ 2^p*(C+B) := by
        gcongr
        simpa using (hBd u).trans (by linarith : B≤C+B)
  · have hu' : 1≤|u| := le_of_lt (lt_of_not_ge hu)
    calc
      _ ≤ (2*|u|)^p*‖bumpHat w u‖ := by
        gcongr
        linarith
      _ = 2^p*(|u|^p*‖bumpHat w u‖) := by rw [mul_pow]; ring
      _ ≤ 2^p*(C+B) := by
        gcongr
        exact (hCd u).trans (by linarith)

/-- A useful absolutely summable integer majorant; it has no singularity at zero. -/
theorem summable_int_shifted_pow {p : ℕ} (hp : 1 < p) :
    Summable (fun ℓ : ℤ => (1:ℝ)/(1+(ℓ.natAbs:ℝ))^p) := by
  have hs : Summable (fun n : ℕ => (1:ℝ)/(n:ℝ)^p) :=
    Real.summable_one_div_nat_pow.2 hp
  have hs' := (summable_nat_add_iff (f:=fun n : ℕ => (1:ℝ)/(n:ℝ)^p) 1).2 hs
  apply Summable.of_nat_of_neg
  all_goals
    simpa [Int.natAbs_neg, Nat.cast_add, add_comm] using hs'

/-- The tail of the actual scaled-lattice Fourier identity has a uniform 32nd-power bound. -/
theorem bumpPoisson_error {a : ℝ} (w : SmoothBump a) :
    ∃ C : ℝ, 0 < C ∧ ∀ h v s : ℝ, 0<h → h≤1 → |v|≤1 →
      ‖(∑' j : ℤ, (h:ℂ)*(w.w (h*(s+(j:ℝ))):ℂ)*
        Complex.exp (↑(Real.pi*v*(h*(s+(j:ℝ))))*Complex.I)) -
        bumpHat w v‖ ≤ C*h^32 := by
  obtain ⟨B,hB,hBd⟩ := bumpHat_weight_decay w 32
  let g : ℤ → ℝ := fun i => 1/(1+(i.natAbs:ℝ))^32
  have hg : Summable g := summable_int_shifted_pow (by norm_num)
  let S := ∑' i : ℤ, g i
  have hS : 0≤S := tsum_nonneg fun i => by dsimp [g]; positivity
  refine ⟨B*(S+1),by positivity,?_⟩
  intro h v s hh hh1 hv
  let F : ℤ → ℂ := fun i => bumpHat w (2*(i:ℝ)/h-v)*
    Complex.exp (↑(2*Real.pi*(i:ℝ)*s)*Complex.I)
  let E : ℤ → ℂ := fun i => if i=0 then 0 else F i
  have hbound (i : ℤ) : ‖E i‖ ≤ (B*h^32)*g i := by
    by_cases hi : i=0
    · simp [E,hi]
      positivity
    have hiabs : (i.natAbs:ℝ) = |(i:ℝ)| := by
      simp only [Nat.cast_natAbs, Int.cast_abs]
    have hiR : (1:ℝ) ≤ |(i:ℝ)| := by
      rw [← hiabs]
      exact_mod_cast (show 1 ≤ i.natAbs from Int.natAbs_pos.mpr hi)
    have hdiff : 2*|(i:ℝ)| ≤ h*(1+|2*(i:ℝ)/h-v|) := by
      have he : |2*(i:ℝ)/h| ≤ |2*(i:ℝ)/h-v|+|v| := by
        convert abs_add_le (2*(i:ℝ)/h-v) v using 1 <;> ring
      rw [abs_div,abs_mul,abs_of_pos hh,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at he
      have he' := (div_le_iff₀ hh).1 he
      nlinarith [mul_le_mul_of_nonneg_left hv hh.le]
    have hbase : 1+(i.natAbs:ℝ) ≤ h*(1+|2*(i:ℝ)/h-v|) := by
      rw [hiabs]
      linarith
    have hbd := hBd (2*(i:ℝ)/h-v)
    have hN : (1+(i.natAbs:ℝ))^32 * ‖bumpHat w (2*(i:ℝ)/h-v)‖ ≤
        B*h^32 := by
      calc
        _ ≤ (h*(1+|2*(i:ℝ)/h-v|))^32*
              ‖bumpHat w (2*(i:ℝ)/h-v)‖ := by gcongr
        _ = h^32*((1+|2*(i:ℝ)/h-v|)^32*‖bumpHat w (2*(i:ℝ)/h-v)‖) := by
          rw [mul_pow]; ring
        _ ≤ B*h^32 := by rw [mul_comm B]; gcongr
    dsimp only [E,F,g]
    rw [if_neg hi,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
    rw [mul_one_div]
    apply (le_div_iff₀ (by positivity : 0<(1+(i.natAbs:ℝ))^32)).2
    simpa [mul_one_div,mul_comm] using hN
  have hmajor : Summable (fun i => (B*h^32)*g i) := hg.mul_left _
  have hE : Summable E := hmajor.of_norm_bounded hbound
  have hEnorm : Summable (fun i => ‖E i‖) := hmajor.of_norm_bounded fun i => by
    simpa [abs_of_nonneg (norm_nonneg _)] using hbound i
  have hF : Summable F := by
    have hsing : Summable (fun i : ℤ => if i=0 then F 0 else 0) := (hasSum_ite_eq 0 (F 0)).summable
    convert hE.add hsing using 1
    ext i
    by_cases hi : i=0 <;> simp [E,hi]
  have hsplit : (∑' i, F i) = F 0 + ∑' i, E i :=
    hF.tsum_eq_add_tsum_ite 0
  have hzero : F 0 = bumpHat w v := by
    simp [F,bumpHat_even]
  rw [bumpPoisson_scaled w hh v s,show (∑' i : ℤ, bumpHat w (2*(i:ℝ)/h-v)*
      Complex.exp (↑(2*Real.pi*(i:ℝ)*s)*Complex.I)) = ∑' i,F i by rfl,
    hsplit,hzero,add_sub_cancel_left]
  calc
    _ ≤ ∑' i, ‖E i‖ := norm_tsum_le_tsum_norm hEnorm
    _ ≤ ∑' i, (B*h^32)*g i := hEnorm.tsum_le_tsum hbound hmajor
    _ = B*h^32*S := tsum_mul_left
    _ ≤ B*(S+1)*h^32 := by nlinarith [show 0≤h^32 by positivity, mul_nonneg hB.le (pow_nonneg hh.le 32)]

#print axioms bumpPoisson_scaled
#print axioms bumpAlias
#print axioms bumpPoisson_error
end Erdos1991Cesaro.Uniform
