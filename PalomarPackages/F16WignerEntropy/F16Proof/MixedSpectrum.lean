module
public import F16Proof.AmbiguitySymmetry
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Real
@[expose] public section
/-! Source-only countable physical density spectral sums. No finite-rank
restriction and no assumed entropy/purity identity. -/
namespace F16
noncomputable section
open MeasureTheory Finset Complex FourierTransform Filter Set
open scoped BigOperators ENNReal FourierTransform ComplexConjugate
  RealInnerProductSpace ComplexInnerProductSpace
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

variable {m:ℕ}
local notation "ν" => (volume : Measure (Phase m))
abbrev RealPhaseLp (m:ℕ):=Lp ℝ 2 (volume : Measure (Phase m))

theorem weight_le_one (ρ:DensitySpectrum m) (i:ℕ):ρ.weight i≤1 := by
  have h:=ρ.weight_sum.summable.le_tsum i (fun _ _=>ρ.weight_nonneg _)
  simpa [ρ.weight_sum.tsum_eq] using h

theorem weight_sq_summable (ρ:DensitySpectrum m):Summable (fun i=>(ρ.weight i)^2) :=
  Summable.of_nonneg_of_le (fun _=>sq_nonneg _) (fun i=>by
    have h:=mul_le_mul_of_nonneg_left (weight_le_one ρ i) (ρ.weight_nonneg i)
    simpa [pow_two] using h) ρ.weight_sum.summable

theorem purity_le_one (ρ:DensitySpectrum m):purity ρ≤1 := by
  unfold purity
  calc
    _ ≤ ∑' i,ρ.weight i := (weight_sq_summable ρ).tsum_le_tsum (fun i=>by
      have h:=mul_le_mul_of_nonneg_left (weight_le_one ρ i) (ρ.weight_nonneg i)
      simpa [pow_two] using h) ρ.weight_sum.summable
    _ = _ := ρ.weight_sum.tsum_eq

theorem exists_positive_weight (ρ:DensitySpectrum m) : ∃ i,0<ρ.weight i := by
  by_contra! h
  have he : ρ.weight = 0 := funext fun i=>le_antisymm (h i) (ρ.weight_nonneg i)
  have hn:=ρ.weight_sum.tsum_eq
  simp [he] at hn

theorem purity_pos (ρ:DensitySpectrum m):0<purity ρ := by
  obtain ⟨i,hi⟩:=exists_positive_weight ρ
  exact (sq_pos_of_pos hi).trans_le ((weight_sq_summable ρ).le_tsum i
    (fun _ _=>sq_nonneg _))

/-- A weight at least the purity always exists, without computing an argmax. -/
theorem exists_large_weight (ρ:DensitySpectrum m):∃ i,purity ρ≤ρ.weight i := by
  by_contra! h
  obtain ⟨i,hi⟩:=exists_positive_weight ρ
  have hsm := ρ.weight_sum.summable.mul_left (purity ρ)
  have hle (j:ℕ):(ρ.weight j)^2≤purity ρ*ρ.weight j := by
    simpa [pow_two,mul_comm] using
      mul_le_mul_of_nonneg_right (h j).le (ρ.weight_nonneg j)
  have hi' :(ρ.weight i)^2<purity ρ*ρ.weight i := by
    simpa [pow_two,mul_comm] using mul_lt_mul_of_pos_right (h i) hi
  have ht:=Summable.tsum_lt_tsum hle hi' (weight_sq_summable ρ) hsm
  rw [tsum_mul_left,ρ.weight_sum.tsum_eq,mul_one] at ht
  exact (lt_irrefl _) ht

theorem pureAmp_memLp (ρ:DensitySpectrum m) (i:ℕ) :
    MemLp (pureAmp (ρ.wave i)) 2 ν :=
  (amp_memLp (ρ.wave_meas i) (ρ.wave_meas i) (ρ.wave_mem i) (ρ.wave_mem i)).re

def pureLp (ρ:DensitySpectrum m)(i:ℕ):RealPhaseLp m :=
  (pureAmp_memLp ρ i).toLp (pureAmp (ρ.wave i))

theorem pureLp_inner (ρ:DensitySpectrum m)(i j:ℕ):
    inner ℝ (pureLp ρ i) (pureLp ρ j)=if i=j then 1 else 0 := by
  rw [MeasureTheory.L2.inner_def]
  calc
    _ = ∫ z:Phase m,pureAmp (ρ.wave i) z*pureAmp (ρ.wave j) z := by
      apply integral_congr_ae
      filter_upwards [(pureAmp_memLp ρ i).coeFn_toLp,
        (pureAmp_memLp ρ j).coeFn_toLp] with z hi hj
      rw [show pureLp ρ i z=pureAmp (ρ.wave i) z from hi,
        show pureLp ρ j z=pureAmp (ρ.wave j) z from hj]
      simp [RCLike.inner_apply',mul_comm]
    _ = _ := spectral_amp_orthogonal ρ i j

@[simp] theorem pureLp_norm (ρ:DensitySpectrum m)(i:ℕ):‖pureLp ρ i‖=1 := by
  have h:=pureLp_inner ρ i i
  rw [real_inner_self_eq_norm_sq] at h
  have ht : (if i=i then (1:ℝ) else 0)=1:=by simp
  rw [ht] at h
  nlinarith [norm_nonneg (pureLp ρ i)]

def spectralTerm (ρ:DensitySpectrum m)(i:ℕ):RealPhaseLp m:=ρ.weight i • pureLp ρ i

@[simp] theorem spectralTerm_norm (ρ:DensitySpectrum m)(i:ℕ):
    ‖spectralTerm ρ i‖=ρ.weight i := by
  simp [spectralTerm,norm_smul,Real.norm_of_nonneg (ρ.weight_nonneg i)]

theorem spectralTerm_summable (ρ:DensitySpectrum m):Summable (spectralTerm ρ) := by
  apply Summable.of_norm
  simpa only [spectralTerm_norm] using ρ.weight_sum.summable

def mixedLp (ρ:DensitySpectrum m):RealPhaseLp m:=∑' i,spectralTerm ρ i

theorem mixedLp_ae (ρ:DensitySpectrum m):mixedLp ρ =ᵐ[ν] B ρ := by
  have hsm : ∑' i,‖spectralTerm ρ i‖ₑ ≠ ∞ :=
    tsum_eNorm_ne_top_iff_summable_norm.mpr (by simpa only [spectralTerm_norm] using
      ρ.weight_sum.summable)
  have hAE : ∀ᵐ z ∂ν, ∀ i,spectralTerm ρ i z=ρ.weight i*pureAmp (ρ.wave i) z := by
    rw [ae_all_iff]
    intro i
    filter_upwards [Lp.coeFn_smul (ρ.weight i) (pureLp ρ i),
      (pureAmp_memLp ρ i).coeFn_toLp] with z hz h
    change (ρ.weight i • pureLp ρ i : RealPhaseLp m) z=ρ.weight i*pureAmp (ρ.wave i) z
    rw [hz]
    change ρ.weight i*pureLp ρ i z=ρ.weight i*pureAmp (ρ.wave i) z
    rw [show pureLp ρ i z=pureAmp (ρ.wave i) z from h]
  filter_upwards [Lp.coeFn_tsum hsm,hAE] with z hz h
  unfold B mixedLp
  rw [hz]
  exact tsum_congr h

theorem B_memLp (ρ:DensitySpectrum m):MemLp (B ρ) 2 ν :=
  MemLp.ae_eq (mixedLp_ae ρ) (Lp.memLp _)

theorem mixed_inner_pure (ρ:DensitySpectrum m)(i:ℕ):
    inner ℝ (pureLp ρ i) (mixedLp ρ)=ρ.weight i := by
  unfold mixedLp
  change innerSL ℝ (pureLp ρ i) (∑' j,spectralTerm ρ j)=_
  rw [(innerSL ℝ (pureLp ρ i)).map_tsum (spectralTerm_summable ρ)]
  simp only [innerSL_apply_apply,spectralTerm,inner_smul_right,pureLp_inner]
  rw [tsum_eq_single i]
  · simp
  · intro j hj
    simp [Ne.symm hj]

theorem mixed_normSq (ρ:DensitySpectrum m):‖mixedLp ρ‖^2=purity ρ := by
  rw [←real_inner_self_eq_norm_sq]
  conv_lhs => arg 2; unfold mixedLp
  change innerSL ℝ (mixedLp ρ) (∑' j,spectralTerm ρ j)=_
  rw [(innerSL ℝ (mixedLp ρ)).map_tsum (spectralTerm_summable ρ)]
  unfold purity
  apply tsum_congr
  intro j
  simp only [innerSL_apply_apply,spectralTerm,inner_smul_right]
  rw [real_inner_comm,mixed_inner_pure,pow_two]

theorem B_normSq (ρ:DensitySpectrum m):
    (∫ z:Phase m,(B ρ z)^2)=purity ρ := by
  rw [←mixed_normSq,←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mixedLp_ae ρ] with z hz
  rw [pow_two,←hz]
  rfl

theorem other_weight_bound (ρ:DensitySpectrum m)(i j:ℕ)(hij:j≠i):
    ρ.weight j≤1-ρ.weight i := by
  have h:= ρ.weight_sum.summable.sum_le_tsum {i,j} (fun k _=>ρ.weight_nonneg k)
  rw [Finset.sum_pair (Ne.symm hij),ρ.weight_sum.tsum_eq] at h
  linarith

theorem purity_split_bound (ρ:DensitySpectrum m)(i:ℕ):
    purity ρ≤(ρ.weight i)^2+(1-ρ.weight i)^2 := by
  have hwt:=ρ.weight_sum.summable.tsum_eq_add_tsum_ite i
  rw [ρ.weight_sum.tsum_eq] at hwt
  have ht: (∑' j,if j=i then 0 else ρ.weight j)=1-ρ.weight i := by linarith
  have hSq: purity ρ=(ρ.weight i)^2+(∑' j,if j=i then 0 else (ρ.weight j)^2) :=
    (weight_sq_summable ρ).tsum_eq_add_tsum_ite i
  have hS : Summable (fun j=>if j=i then 0 else ρ.weight j) :=
    Summable.of_nonneg_of_le (fun j=>by by_cases hj:j=i <;> simp [hj,ρ.weight_nonneg])
      (fun j=>by by_cases hj:j=i <;> simp [hj,ρ.weight_nonneg]) ρ.weight_sum.summable
  have hQ : Summable (fun j=>if j=i then 0 else (ρ.weight j)^2) :=
    Summable.of_nonneg_of_le (fun j=>by by_cases hj:j=i <;> simp [hj,sq_nonneg])
      (fun j=>by by_cases hj:j=i <;> simp [hj,sq_nonneg]) (weight_sq_summable ρ)
  have h:=hQ.tsum_le_tsum (g:=fun j=>(1-ρ.weight i)*(if j=i then 0 else ρ.weight j)) (fun j=>by
    by_cases hj:j=i
    · simp [hj]
    · simp only [hj,ite_false,pow_two]
      exact mul_le_mul_of_nonneg_right (other_weight_bound ρ i j hj) (ρ.weight_nonneg j))
    (hS.mul_left _)
  rw [tsum_mul_left,ht,←pow_two] at h
  linarith

theorem near_pure_error (ρ:DensitySpectrum m)(i:ℕ)(hi:purity ρ≤ρ.weight i):
    ‖pureLp ρ i-mixedLp ρ‖≤Real.sqrt 2*(1-purity ρ) := by
  have hs : ‖pureLp ρ i-mixedLp ρ‖^2=1+purity ρ-2*ρ.weight i:=by
    rw [←real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,
      pureLp_inner]
    simp only [ite_true]
    have hsym : inner ℝ (mixedLp ρ) (pureLp ρ i)=ρ.weight i:=by
      rw [real_inner_comm];exact mixed_inner_pure ρ i
    rw [mixed_inner_pure,hsym,real_inner_self_eq_norm_sq,mixed_normSq]
    ring
  have h2:=purity_split_bound ρ i
  have h1:=weight_le_one ρ i
  have h0:=purity_le_one ρ
  have hη := mul_le_mul_of_nonneg_right
    (show 1-ρ.weight i≤1-purity ρ by linarith)
    (show 0≤(1-ρ.weight i)+(1-purity ρ) by linarith)
  have hsq : (Real.sqrt 2*(1-purity ρ))^2=2*(1-purity ρ)^2:=by
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
  have hpos : 0≤Real.sqrt 2*(1-purity ρ):=by positivity
  apply (sq_le_sq₀ (norm_nonneg _) hpos).mp
  rw [hs,hsq]
  nlinarith

/-- Actual scalar convolution is the L² inner product against the reflected
argument. This is the bridge allowing countable sums to commute with it. -/
def reflectLp (s:Phase m):RealPhaseLp m→ₗᵢ[ℝ]RealPhaseLp m :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun z=>s-z) (phase_reflect_preserving s)

theorem convolution_Lp (ρ:DensitySpectrum m)(s:Phase m):
    convolution (B ρ) (B ρ) s=inner ℝ (mixedLp ρ) (reflectLp s (mixedLp ρ)) := by
  rw [MeasureTheory.L2.inner_def]
  unfold convolution
  apply integral_congr_ae
  filter_upwards [mixedLp_ae ρ,
    Lp.coeFn_compMeasurePreserving (mixedLp ρ) (phase_reflect_preserving s),
    (phase_reflect_preserving s).quasiMeasurePreserving.ae (mixedLp_ae ρ)] with z h hz hz'
  rw [h,show reflectLp s (mixedLp ρ) z=mixedLp ρ (s-z) from hz,hz']
  simp [RCLike.inner_apply',mul_comm]

theorem outer_Lp (ρ:DensitySpectrum m)(s:Phase m)(i j:ℕ):
    inner ℝ (pureLp ρ i) (reflectLp s (pureLp ρ j)) =
      ‖amp (ρ.wave i) (ρ.wave j) ((1/2:ℝ) • s)‖^2 := by
  rw [←outer_interference (ρ.wave_meas i) (ρ.wave_meas j) (ρ.wave_mem i) (ρ.wave_mem j)]
  rw [MeasureTheory.L2.inner_def]
  unfold convolution
  apply integral_congr_ae
  filter_upwards [(pureAmp_memLp ρ i).coeFn_toLp,
    Lp.coeFn_compMeasurePreserving (pureLp ρ j) (phase_reflect_preserving s),
    (phase_reflect_preserving s).quasiMeasurePreserving.ae ((pureAmp_memLp ρ j).coeFn_toLp)]
    with z hi hr hj
  rw [show pureLp ρ i z=pureAmp (ρ.wave i) z from hi,
    show reflectLp s (pureLp ρ j) z=pureLp ρ j (s-z) from hr,
    show pureLp ρ j (s-z)=pureAmp (ρ.wave j) (s-z) from hj]
  simp [RCLike.inner_apply',mul_comm]

/-- The actual mean density is a nonnegative countable mixture of squared
cross-Wigner functions. Derived from Moyal and outer interference. -/
theorem mixed_outer_density (ρ:DensitySpectrum m)(s:Phase m):
    convolution (B ρ) (B ρ) s=
      ∑' i,∑' j,ρ.weight i*ρ.weight j*
        ‖amp (ρ.wave i) (ρ.wave j) ((1/2:ℝ) • s)‖^2 := by
  rw [convolution_Lp]
  unfold mixedLp
  rw [real_inner_comm]
  change innerSL ℝ (reflectLp s (∑' j,spectralTerm ρ j)) (∑' i,spectralTerm ρ i)=_
  rw [(innerSL ℝ _).map_tsum (spectralTerm_summable ρ)]
  apply tsum_congr
  intro i
  rw [innerSL_apply_apply,real_inner_comm]
  let R:RealPhaseLp m→L[ℝ]RealPhaseLp m := (reflectLp s).toContinuousLinearMap
  change innerSL ℝ (spectralTerm ρ i) (R (∑' j,spectralTerm ρ j))=_
  have hsR : Summable (fun j=>R (spectralTerm ρ j)) :=
    (spectralTerm_summable ρ).map R R.continuous
  rw [R.map_tsum (spectralTerm_summable ρ),
    (innerSL ℝ _).map_tsum hsR]
  apply tsum_congr
  intro j
  change inner ℝ (ρ.weight i • pureLp ρ i)
    (reflectLp s (ρ.weight j • pureLp ρ j))=_
  rw [map_smul,real_inner_smul_left,inner_smul_right,outer_Lp]
  ring

end
end F16
