module
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section
/-! F16 raw physical model. This is a source-only draft, NOT a verified
physical theorem. Position is actual Euclidean R^m. Phase is actual R^(2m)
with momentum coordinate divided by 2π relative to paper (q,p)->(q,p/2π).
Thus (2π)^(-m) dq dp becomes ordinary volume. This avoids any surrogate
assumptions about the Wigner function or Fourier transform. -/
namespace F16
noncomputable section
open MeasureTheory Complex FourierTransform Filter Set
open scoped BigOperators ENNReal FourierTransform ComplexConjugate
  RealInnerProductSpace ComplexInnerProductSpace
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

abbrev Pos (m:ℕ) := EuclideanSpace ℝ (Fin m)
abbrev Phase (m:ℕ) := WithLp 2 (Pos m × Pos m)
abbrev Wave (m:ℕ) := Pos m → ℂ
abbrev PhaseL2 (m:ℕ) := Lp ℂ 2 (volume : Measure (Phase m))

def phasePair {m:ℕ} (q p:Pos m) : Phase m := WithLp.toLp 2 (q,p)
def waveSq {m:ℕ} (f:Wave m) : ℝ := ∫ x, ‖f x‖^2
def waveInner {m:ℕ} (f g:Wave m) : ℂ := ∫ x, star (f x)*g x

/-- Countable spectral representation of a positive trace-one trace-class
operator on complex L²(R^m). All normalized orthogonal Borel representatives
are allowed, with infinitely many zero coefficients allowed. On m≥1 this
represents every density operator by the spectral theorem. -/
structure DensitySpectrum (m:ℕ) where
  wave : ℕ → Wave m
  weight : ℕ → ℝ
  wave_meas : ∀ i, Measurable (wave i)
  wave_mem : ∀ i, MemLp (wave i) 2 volume
  wave_sq : ∀ i, waveSq (wave i)=1
  wave_orthogonal : ∀ i j, i≠j → waveInner (wave i) (wave j)=0
  weight_nonneg : ∀ i, 0≤weight i
  weight_sum : HasSum weight 1

/-- The literal rescaled physical complex position kernel.
The integral below is the inverse standard Fourier transform in u. -/
def kernel {m:ℕ} (f g:Wave m) (q:Pos m) (u:Pos m) : ℂ :=
  star (f ((1/2:ℝ) • q+u))*g ((1/2:ℝ) • q-u)

def amp {m:ℕ} (f g:Wave m) (z:Phase m) : ℂ :=
  ∫ u:Pos m,
    Complex.exp ((2*Real.pi*inner ℝ u z.snd:ℝ)*Complex.I) * kernel f g z.fst u

def pureAmp {m:ℕ} (f:Wave m) (z:Phase m) : ℝ := (amp f f z).re

def B {m:ℕ} (ρ:DensitySpectrum m) (z:Phase m) : ℝ :=
  ∑' i, ρ.weight i*pureAmp (ρ.wave i) z

def M (m:ℕ) : ℝ := (2:ℝ)^m

/-- Wigner evaluated on unscaled physical position and momentum with hbar=1.
Eq. (1) of the paper (the opposite exponential sign is paired with
the conjugated density kernel). -/
def physicalWigner {m:ℕ} (ρ:DensitySpectrum m) (r:Phase m) : ℝ :=
  (Real.pi^m)⁻¹ * ∑' i, ρ.weight i *
    (∫ u:Pos m, Complex.exp ((2*inner ℝ u r.snd:ℝ)*Complex.I) *
      star (ρ.wave i (r.fst+u))*ρ.wave i (r.fst-u)).re

def WignerPositive {m:ℕ} (ρ:DensitySpectrum m) : Prop :=
  ∀ r, 0≤physicalWigner ρ r

/-- Extended entropy, which includes infinite positive Shannon entropy.
Since a Wigner-positive normalized state satisfies W≤π^-m≤1, the
nonnegative part is the literal full entropy integral. -/
def shannon {m:ℕ} (ρ:DensitySpectrum m) : ℝ≥0∞ :=
  ∫⁻ r:Phase m, ENNReal.ofReal (-(physicalWigner ρ r)*Real.log (physicalWigner ρ r))

def renyiIntegral {m:ℕ} (ρ:DensitySpectrum m) (α:ℝ) : ℝ≥0∞ :=
  ∫⁻ r:Phase m, ENNReal.ofReal (Real.rpow (physicalWigner ρ r) α)

def purity {m:ℕ} (ρ:DensitySpectrum m) : ℝ := ∑' i, (ρ.weight i)^2

def ShannonTarget : Prop :=
  ∀ (m:ℕ), 0<m → ∀ ρ:DensitySpectrum m, WignerPositive ρ →
    ENNReal.ofReal ((m:ℝ)*Real.log (2*Real.pi)+1/960) < shannon ρ

/-- Exact extended-entropy comparison, exponentiating with appropriate
direction avoids giving Real.log an infinite input. -/
def RenyiTarget : Prop :=
  ∀ (m:ℕ), 0<m → ∀ ρ:DensitySpectrum m, WignerPositive ρ →
    ∀ α:ℝ, 0<α → α<2 →
      let lower := (m:ℝ)*Real.log (2*Real.pi)+(2-α)/4000
      if α=1 then ENNReal.ofReal lower < shannon ρ
      else if α<1 then ENNReal.ofReal (Real.exp ((1-α)*lower)) < renyiIntegral ρ α
      else renyiIntegral ρ α < ENNReal.ofReal (Real.exp ((1-α)*lower))

/-- The actual density of the normalized-coordinate mean of independent
phase-space draws. -/
def convolution {m:ℕ} (a b:Phase m→ℝ) (s:Phase m) : ℝ :=
  ∫ z, a z*b (s-z)
def averageDensity {m:ℕ} (p:Phase m→ℝ) (h:Phase m) : ℝ :=
  M m^2*convolution p p ((2:ℝ) • h)
def TV {m:ℕ} (p q:Phase m→ℝ) : ℝ := (1/2)*∫ z,|p z-q z|

theorem amp_fourierInv {m:ℕ} (f g:Wave m) (z:Phase m) :
    amp f g z=𝓕⁻ (kernel f g z.fst) z.snd := by
  rw [Real.fourierInv_eq']
  unfold amp
  rfl

theorem waveSq_shift {m:ℕ} (f:Wave m) (a:Pos m) :
    (∫ u:Pos m, ‖f (a+u)‖^2)=waveSq f := by
  exact integral_add_left_eq_self (fun u:Pos m=>‖f u‖^2) a

theorem waveSq_reflect {m:ℕ} (f:Wave m) (a:Pos m) :
    (∫ u:Pos m, ‖f (a-u)‖^2)=waveSq f := by
  calc
    _ = ∫ u:Pos m, ‖f (a+u)‖^2 := by
      simpa only [sub_eq_add_neg] using
        (integral_neg_eq_self (fun u:Pos m=>‖f (a+u)‖^2) volume)
    _ = _ := waveSq_shift f a

theorem memLp_shift {m:ℕ} {f:Wave m} (hf:MemLp f 2 volume) (a:Pos m) :
    MemLp (fun u=>f (a+u)) 2 volume :=
  hf.comp_measurePreserving (measurePreserving_add_left volume a)

theorem memLp_reflect {m:ℕ} {f:Wave m} (hf:MemLp f 2 volume) (a:Pos m) :
    MemLp (fun u=>f (a-u)) 2 volume := by
  simpa only [Function.comp_def,sub_eq_add_neg] using
    (memLp_shift hf a).comp_measurePreserving (Measure.measurePreserving_neg volume)

theorem kernel_integrable {m:ℕ} {f g:Wave m}
    (hf:Measurable f) (hg:Measurable g)
    (hfm:MemLp f 2 volume) (hgm:MemLp g 2 volume) (q:Pos m) :
    Integrable (kernel f g q) volume := by
  let a := (1/2:ℝ) • q
  have h1 := memLp_shift hfm a
  have h2 := memLp_reflect hgm a
  have hstar : MemLp (fun u=>star (f (a+u))) 2 volume :=
    h1.congr_norm ((continuous_star.measurable.comp (hf.comp (measurable_const.add measurable_id))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u=>by simp)
  exact hstar.integrable_mul h2

theorem amp_bound {m:ℕ} {f g:Wave m}
    (hfm:MemLp f 2 volume) (hgm:MemLp g 2 volume) (z:Phase m) :
    ‖amp f g z‖≤Real.sqrt (waveSq f)*Real.sqrt (waveSq g) := by
  rw [amp_fourierInv,Real.fourierInv_eq_fourier_neg]
  apply (Real.norm_fourier_le_integral_norm _ _).trans
  let a := (1/2:ℝ) • z.fst
  have h1 : MemLp (fun u=>f (a+u)) (ENNReal.ofReal 2) volume := by simpa using memLp_shift hfm a
  have h2 : MemLp (fun u=>g (a-u)) (ENNReal.ofReal 2) volume := by simpa using memLp_reflect hgm a
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two h1 h2
  simp only [ENNReal.ofReal_ofNat,Real.rpow_two,←Real.sqrt_eq_rpow,
    waveSq_shift,waveSq_reflect] at h
  simpa only [kernel,norm_mul,norm_star] using h

theorem amp_measurable {m:ℕ} {f g:Wave m} (hf:Measurable f) (hg:Measurable g) :
    Measurable (amp f g) := by
  unfold amp kernel
  apply StronglyMeasurable.measurable
  let F (p:Phase m × Pos m):ℂ := Complex.exp ((2*Real.pi*inner ℝ p.2 p.1.snd:ℝ)*Complex.I)*
    (star (f ((1/2:ℝ) • p.1.fst+p.2))*g ((1/2:ℝ) • p.1.fst-p.2))
  have hm : Measurable F := by
    have hq : Continuous (fun p:Phase m×Pos m=>p.1.fst) :=
      (WithLp.continuous_fst 2 (Pos m) (Pos m)).comp continuous_fst
    have hp : Continuous (fun p:Phase m×Pos m=>p.1.snd) :=
      (WithLp.continuous_snd 2 (Pos m) (Pos m)).comp continuous_fst
    have ha : Continuous (fun p:Phase m×Pos m=>(1/2:ℝ) • p.1.fst+p.2) :=
      (hq.const_smul (1/2:ℝ)).add continuous_snd
    have hb : Continuous (fun p:Phase m×Pos m=>(1/2:ℝ) • p.1.fst-p.2) :=
      (hq.const_smul (1/2:ℝ)).sub continuous_snd
    have he : Continuous (fun p:Phase m×Pos m=>Complex.exp
        ((2*Real.pi*inner ℝ p.2 p.1.snd:ℝ)*Complex.I)) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        ((continuous_snd.inner hp).const_mul (2*Real.pi))).mul continuous_const)
    exact he.measurable.mul ((continuous_star.measurable.comp (hf.comp ha.measurable)).mul
      (hg.comp hb.measurable))
  exact hm.stronglyMeasurable.integral_prod_right'

/-- Direct conjugate symmetry, via the measure-preserving u→−u change. -/
theorem amp_conj {m:ℕ} (f g:Wave m) (z:Phase m) :
    star (amp f g z)=amp g f z := by
  let a := (1/2:ℝ) • z.fst
  let K (u:Pos m):ℂ:=Complex.exp ((2*Real.pi*inner ℝ u z.snd:ℝ)*Complex.I)
  have hk(u:Pos m):star (K u)=K (-u):=by
    unfold K
    rw [Complex.star_def,←Complex.exp_conj,inner_neg_left]
    simp only [map_mul,Complex.conj_I,Complex.conj_ofReal,inner_neg_left]
    congr 1
    push_cast
    ring
  change star (∫ u:Pos m,K u* (star (f (a+u))*g (a-u))) =
    ∫ u:Pos m,K u*(star (g (a+u))*f (a-u))
  change conj (∫ u:Pos m,K u*(star (f (a+u))*g (a-u))) = _
  rw [←integral_conj]
  calc
    _ = ∫ u:Pos m,K (-u)*(star (g (a+(-u)))*f (a-(-u))) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun u=>by
        simp only [starRingEnd_apply,star_mul,star_star,hk,sub_neg_eq_add,←sub_eq_add_neg]
        ring
    _ = _ := integral_neg_eq_self
      (fun u:Pos m=>K u*(star (g (a+u))*f (a-u))) volume

theorem amp_self_real {m:ℕ} (f:Wave m) (z:Phase m) : (amp f f z).im=0 := by
  have he := congrArg Complex.im (amp_conj f f z)
  simp [Complex.star_def] at he
  linarith

theorem pureAmp_measurable {m:ℕ} {f:Wave m} (hf:Measurable f) :
    Measurable (pureAmp f) :=
  Complex.continuous_re.measurable.comp (amp_measurable hf hf)

theorem pureAmp_abs_bound {m:ℕ} {f:Wave m} (hf:MemLp f 2 volume)
    (hn:waveSq f=1) (z:Phase m) : |pureAmp f z|≤1 := by
  have hb:=amp_bound hf hf z
  rw [hn,Real.sqrt_one,one_mul] at hb
  exact (Complex.abs_re_le_norm _).trans hb

theorem B_measurable {m:ℕ} (ρ:DensitySpectrum m) : Measurable (B ρ) := by
  unfold B
  apply Measurable.tsum
  intro i
  exact measurable_const.mul (pureAmp_measurable (ρ.wave_meas i))

theorem B_abs_bound {m:ℕ} (ρ:DensitySpectrum m) (z:Phase m) : |B ρ z|≤1 := by
  have hb (i:ℕ): ‖ρ.weight i*pureAmp (ρ.wave i) z‖≤ρ.weight i := by
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (ρ.weight_nonneg i),Real.norm_eq_abs]
    simpa using mul_le_mul_of_nonneg_left
      (pureAmp_abs_bound (ρ.wave_mem i) (ρ.wave_sq i) z) (ρ.weight_nonneg i)
  have hs := ρ.weight_sum.summable
  have hsn : Summable (fun i=>‖ρ.weight i*pureAmp (ρ.wave i) z‖) :=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hb hs
  unfold B
  rw [←Real.norm_eq_abs]
  calc
    ‖∑' i,ρ.weight i*pureAmp (ρ.wave i) z‖
      ≤ ∑' i,‖ρ.weight i*pureAmp (ρ.wave i) z‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' i,ρ.weight i := hsn.tsum_le_tsum hb hs
    _ = 1 := ρ.weight_sum.tsum_eq

/-- Actual normalized coordinate relation, not an assumed Wigner identity. -/
theorem Wigner_rescale {m:ℕ} (ρ:DensitySpectrum m) (r:Phase m) :
    physicalWigner ρ r =
      (Real.pi^m)⁻¹ * B ρ (phasePair ((2:ℝ) • r.fst) (Real.pi⁻¹ • r.snd)) := by
  unfold physicalWigner B pureAmp amp kernel
  congr 1
  apply tsum_congr
  intro i
  congr 2
  apply integral_congr_ae
  exact Eventually.of_forall fun u=>by
    simp only [phasePair,WithLp.toLp_fst,WithLp.toLp_snd,smul_smul,inner_smul_right,
      RCLike.conj_to_real,show (1/2:ℝ)*2=1 by norm_num,one_smul]
    have hphase : (2*Real.pi*(Real.pi⁻¹*inner ℝ u r.snd):ℝ) = 2*inner ℝ u r.snd := by
      field_simp [Real.pi_ne_zero]
    rw [hphase]
    ring

theorem B_nonneg {m:ℕ} (ρ:DensitySpectrum m) (hρ:WignerPositive ρ)
    (z:Phase m) : 0≤B ρ z := by
  have hw := hρ (phasePair ((1/2:ℝ) • z.fst) (Real.pi • z.snd))
  rw [Wigner_rescale] at hw
  have he : phasePair ((2:ℝ) • (phasePair ((1/2:ℝ) • z.fst) (Real.pi • z.snd)).fst)
      (Real.pi⁻¹ • (phasePair ((1/2:ℝ) • z.fst) (Real.pi • z.snd)).snd)=z := by
    simp [phasePair,smul_smul,Real.pi_ne_zero]
    rfl
  rw [he] at hw
  exact nonneg_of_mul_nonneg_right hw (by positivity)

end
end F16
