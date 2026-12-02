module
public import ClarkeMultiplicity
public import VeroneseFinite
@[expose] public section
namespace ClarkeDilates
open PowerSeries
noncomputable section

theorem coeff_scaled_shift (c:ℤ)(j r:ℕ)(f:Series):
    coeff r (C c*X^j*f)=c*(if j≤r then coeff (r-j) f else 0) := by
  rw [mul_assoc,coeff_C_mul,coeff_X_pow_mul']

theorem coeff_count (m k:ℕ):
    coeff k (actualCount exampleVertices 6 m)=(fullCount (m*k):ℤ) := by
  simp [actualCount,actualPoints_eq]

theorem coeff_fixed_count (m k:ℕ):
    coeff k (actualFixedSeries exampleVertices 6 exampleSigma m)=(actualFixedCount (m*k):ℤ) := by
  simp [actualFixedSeries,actualFixedPoints_eq]

theorem dimCoeff_actual (m r:ℕ):
    (coeff (R:=ℤ) r (dimNum 4 3 (actualCount exampleVertices 6 m)):ℚ)=dimCoeff m r := by
  let f:=actualCount exampleVertices 6 m
  change (coeff (R:=ℤ) r (dimNum 4 3 f):ℚ)=_
  have h : dimNum 4 3 f =
      f-C 7*X^1*f+C 21*X^2*f-C 35*X^3*f+C 35*X^4*f-C 21*X^5*f+C 7*X^6*f-C 1*X^7*f := by
    simp [dimNum,map_ofNat,map_one]
    ring
  rw [h]
  simp only [map_add,map_sub,coeff_scaled_shift,f,coeff_count]
  unfold dimCoeff dimensionFilter truncated
  push_cast
  simp

theorem traceCoeff_actual (m r:ℕ):
    (coeff (R:=ℤ) r (involNum 4 3 (actualFixedSeries exampleVertices 6 exampleSigma m)):ℚ)=traceCoeff m r := by
  let f:=actualFixedSeries exampleVertices 6 exampleSigma m
  change (coeff (R:=ℤ) r (involNum 4 3 f):ℚ)=_
  have h : involNum 4 3 f =
      f-C 1*X^1*f-C 3*X^2*f+C 3*X^3*f+C 3*X^4*f-C 3*X^5*f-C 1*X^6*f+C 1*X^7*f := by
    simp [involNum,map_ofNat,map_one]
    ring
  rw [h]
  simp only [map_add,map_sub,coeff_scaled_shift,f,coeff_fixed_count]
  unfold traceCoeff traceFilter truncated
  push_cast
  simp

theorem actual_effective_iff (m:ℕ):
    actualEffective exampleVertices 6 exampleSigma m↔effective m := by
  unfold actualEffective effective dominates
  rw [plusMultiplicity_example,minusMultiplicity_example]
  constructor
  · intro h r
    have H : |(coeff (R:=ℤ) r (involNum 4 3 (actualFixedSeries exampleVertices 6 exampleSigma m)):ℚ)|≤
      (coeff (R:=ℤ) r (dimNum 4 3 (actualCount exampleVertices 6 m)):ℚ) := by exact_mod_cast h r
    rw [dimCoeff_actual,traceCoeff_actual] at H
    exact abs_le.mp H
  · intro h r
    have H:=abs_le.mpr (h r)
    rw [←traceCoeff_actual,←dimCoeff_actual] at H
    exact_mod_cast H

/-- Counterexample to the suggested dichotomy in Clarke Question 8.8:
exactly every positive dilation other than the original is effective. -/
theorem clarke_example_effective_exact (m:ℕ)(hm:0<m):
    actualEffective exampleVertices 6 exampleSigma m ↔ 2≤m := by
  rw [actual_effective_iff,effective_iff_ge_two m hm]

/-- The original non-effective Example 5.6 becomes effective at all odd dilates ≥3. -/
theorem clarke_suggested_dichotomy_false :
    ¬actualEffective exampleVertices 6 exampleSigma 1 ∧
      ∀a:ℕ,actualEffective exampleVertices 6 exampleSigma (2*a+3) := by
  constructor
  · rw [clarke_example_effective_exact 1 (by decide)];decide
  · intro a
    rw [clarke_example_effective_exact (2*a+3) (by omega)]
    omega

/-- The auxiliary fixed rational numerator positivity is the already-established
Lemma 8.1 of the source. The missing odd part is unconditional. -/
theorem clarke_all_dilates_from_known_fixed_positivity {d:ℕ}
    (V:Finset (Fin d→ℤ))(height:Fin d)(σ:Matrix (Fin d) (Fin d) ℤ)
    (m:ℕ)(hm:0<m)(h:actualEffective V height σ 1)
    (hH:minusMultiplicity σ≤plusMultiplicity σ ∨
      nonnegative (HNum (plusMultiplicity σ) (actualFixedSeries V height σ 1))):
    actualEffective V height σ m := by
  unfold actualEffective at h ⊢
  rw [←actualCount_select V height m,←actualFixed_select V height σ m]
  exact all_veronese_effective _ _ m hm _ _ h hH

#print axioms clarke_example_effective_exact
#print axioms clarke_suggested_dichotomy_false
#print axioms clarke_all_dilates_from_known_fixed_positivity
end
end ClarkeDilates
