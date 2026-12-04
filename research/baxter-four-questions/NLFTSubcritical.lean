module
public import NLFTCutResidual

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators Topology
open Filter
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

/-- Genuine bilateral compact nonlinear Fourier transform: both ordered
finite-product entries converge in the actual coefficient l² space.
This includes all l² native potentials, with no convergence assumption
beyond the proven bilateral existence theorem. -/
def ActualCompactNLFT (F a b:FourierL2):Prop :=
  Tendsto (fun J:ℕ=>l2Emb (bilateralPair F J).a) atTop (𝓝 a) ∧
  Tendsto (fun J:ℕ=>l2Emb (bilateralPair F J).b) atTop (𝓝 b)

theorem actual_compact_exists (F:FourierL2):∃a b:FourierL2,ActualCompactNLFT F a b :=
  bilateral_L2_exists F

/-- Normalized exterior outer datum in its defining Fourier half-log form:
a=exp(P_{<0} log(1-|b|²)+(log(1-|b|²))_0/2).
For ||b||_A<1 the series is proved convergent and the reciprocal, determinant,
and positive normalization have all been established in the actual
Wiener algebra. This is the usual normalized Hardy outer, not a
surrogate Riemann-Hilbert hypothesis. -/
def CanonicalOuterCompactNLFT (F:FourierL2)(b:Wiener):Prop :=
  ActualCompactNLFT F (wToL2 (canonicalOuter b)) (wToL2 b)

lemma cutDelta_tendsto (F:FourierL2)(b:Wiener)(h:CanonicalOuterCompactNLFT F b):
    Tendsto (cutDelta F b) atTop (𝓝 0) := by
  have ha:=h.1.sub (tendsto_const_nhds (x:=wToL2 (canonicalOuter b)))
  have hb:=h.2.sub (tendsto_const_nhds (x:=wToL2 b))
  have hA:=ha.norm
  have hB:=hb.norm
  have hh:=hA.add hB
  change Tendsto (fun J:ℕ=>norm2W (wEmb (bilateralPair F J).a-canonicalOuter b)+norm2W (wEmb (bilateralPair F J).b-b)) atTop (𝓝 0)
  simpa only [sub_self,norm_zero,zero_add,cutDelta,norm2W,map_sub,wToL2_emb] using hh

lemma actual_normalizer_tendsto (F:FourierL2)(b:Wiener)(hb:‖b‖<1)
    (h:CanonicalOuterCompactNLFT F b):
    Tendsto (bilateralNormalizer F) atTop (𝓝 (outerA0 b)) := by
  have H:=l2_eval_tendsto h.1 0
  have Hr: Tendsto (fun J:ℕ=>((l2Emb (bilateralPair F J).a) 0).re)
      atTop (𝓝 (Complex.re ((wToL2 (canonicalOuter b)) 0))) :=
    (Complex.continuous_re.tendsto _).comp H
  simpa only [l2Emb_apply,bilateral_a_const,Complex.ofReal_re,
    wToL2_apply,canonical_const b hb] using Hr

/-- Pointwise actual peeling bound after taking the bilateral product limit. -/
theorem actual_stopped_coeff_bound (F:FourierL2)(b:Wiener)(hb:‖b‖<1)
    (h:CanonicalOuterCompactNLFT F b)(n:ℤ):
    outerA0 b*‖F n‖≤‖wcoef (b*wNeumann b n) n‖ := by
  let C:ℝ:=‖canonicalInverse b‖+‖b‖*((1+‖b‖*‖canonicalInverse b‖)/(1-‖b‖^2))
  have hL:Tendsto (fun J:ℕ=>bilateralNormalizer F J*‖F n‖) atTop
      (𝓝 (outerA0 b*‖F n‖)):=(actual_normalizer_tendsto F b hb h).mul_const _
  have hR:Tendsto (fun J:ℕ=>‖wcoef (b*wNeumann b n) n‖+C*cutDelta F b J)
      atTop (𝓝 ‖wcoef (b*wNeumann b n) n‖) := by
    simpa using (tendsto_const_nhds.add ((cutDelta_tendsto F b h).const_mul C))
  apply le_of_tendsto_of_tendsto hL hR
  filter_upwards [eventually_ge_atTop n.natAbs] with J hJ
  have hNorm:bilateralNormalizer F J≤leftNormalizer F n J := by
    rw [bilateral_normalizer_cut F n J hJ]
    exact mul_le_of_le_one_right (leftNormalizer_bounds F n J).1.le (rightNormalizer_bounds F n J).2
  exact (mul_le_mul_of_nonneg_right hNorm (norm_nonneg _)).trans (cut_coeff_bound F b hb n J hJ)

/-- Exact l¹ summability and uniform inverse estimate up to the unit Wiener
radius, for the true bilateral compact nonlinear Fourier transform of
every square-summable potential having normalized exterior outer a. -/
theorem compact_inverse_subcritical (F:FourierL2)(b:Wiener)(hb:‖b‖<1)
    (h:CanonicalOuterCompactNLFT F b):
    Summable (fun n:ℤ=>‖F n‖) ∧
      (∑' n:ℤ,‖F n‖)≤‖b‖/((1-‖b‖^2)*Real.sqrt (1-‖b‖^2)) := by
  have hd:0<1-‖b‖^2:=by nlinarith [norm_nonneg b]
  have hs:0<Real.sqrt (1-‖b‖^2):=Real.sqrt_pos.mpr hd
  have hK:0<(1-‖b‖^2)*Real.sqrt (1-‖b‖^2):=mul_pos hd hs
  have hfinite (S:Finset ℤ):
      ∑ n ∈ S,‖F n‖≤‖b‖/((1-‖b‖^2)*Real.sqrt (1-‖b‖^2)) := by
    have hA:Real.sqrt (1-‖b‖^2)*(∑ n ∈ S,‖F n‖)≤∑ n ∈ S,‖wcoef (b*wNeumann b n) n‖ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro n hn
      exact (mul_le_mul_of_nonneg_right (canonical_a0_lower b hb) (norm_nonneg _)).trans
        (actual_stopped_coeff_bound F b hb h n)
    have hB:=hA.trans (wNeumann_sum_bound b S hb)
    apply (le_div_iff₀ hK).mpr
    have hC:= (le_div_iff₀ hd).mp hB
    nlinarith [show (∑ n ∈ S,‖F n‖)*((1-‖b‖^2)*Real.sqrt (1-‖b‖^2))=
      (Real.sqrt (1-‖b‖^2)*(∑ n ∈ S,‖F n‖))*(1-‖b‖^2) by ring]
  exact ⟨summable_of_sum_le (fun _=>norm_nonneg _) hfinite,
    Real.tsum_le_of_sum_le (fun _=>norm_nonneg _) hfinite⟩

#print axioms actual_compact_exists
#print axioms compact_inverse_subcritical
end BaxterNLFT
end

