module
public import OptimalLower
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section
noncomputable section
open scoped BigOperators MeasureTheory
open MeasureTheory FiniteQuantumNoUnit
namespace OptimalModPR
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

variable {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]

/-- Exact modular support of an arbitrary ordinary random-seed mixture
forces perfect modular support for almost every individual seed. Each
component is the actual nonsignalling output table of the fixed-tape
protocol. No finite or countable support of the seed law is needed. -/
theorem ordinary_seed_perfect_ae (μ : Measure Ω)
    (P : Ω → NSBehavior Bool Bool (ZMod d) (ZMod d))
    (hint : ∀ x y a b, Integrable (fun ω => (P ω).prob x y a b) μ)
    (hperfect : ∀ x y a b, b ≠ a+(if x && y then 1 else 0) →
      (∫ ω,(P ω).prob x y a b ∂μ)=0) :
    ∀ᵐ ω ∂μ, PerfectMod (P ω) := by
  have he (x y : Bool) (a b : ZMod d) :
      ∀ᵐ ω ∂μ, b ≠ a+(if x && y then 1 else 0) →
        (P ω).prob x y a b=0 := by
    by_cases hb : b ≠ a+(if x && y then 1 else 0)
    · have hz : (fun ω=>(P ω).prob x y a b)=ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun ω=>(P ω).nonneg x y a b)
          (hint x y a b)).mp (hperfect x y a b hb)
      filter_upwards [hz] with ω hω
      exact fun _ => hω
    · exact Filter.Eventually.of_forall (fun ω h => False.elim (hb h))
  simp only [PerfectMod,ae_all_iff]
  intro x y a b h
  filter_upwards [he x y a b] with ω hω
  exact hω h

/-- Any integrated ordinary-seed simulation with exact target support has
at least the optimal dyadic expected cost. The finite-tail hypothesis
says that C(ω), the conditional expected total number of distinct boxes,
dominates every finite partial sum of Alice's actual local stopping tails.
This is automatic for a real finite-expectation resource count: total
distinct boxes are at least the chronological local queries. This formulation
does not assume separate integrability or summability of the local tails. -/
theorem ordinary_seed_expected_lower (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Ω → NSBehavior Bool Bool (ZMod d) (ZMod d))
    (H : Ω → HaltPrefix d) (C : Ω → ℝ)
    (hint : ∀ x y a b, Integrable (fun ω => (P ω).prob x y a b) μ)
    (hperfect : ∀ x y a b, b ≠ a+(if x && y then 1 else 0) →
      (∫ ω,(P ω).prob x y a b ∂μ)=0)
    (hMarg : ∀ᵐ ω ∂μ, ∀ a : Fin d,
      eventualMass (H ω) a = (P ω).left false (a.val : ZMod d))
    (hCost : ∀ᵐ ω ∂μ, ∀ N : ℕ,
      (∑ j ∈ Finset.range N, tailMass (H ω) j) ≤ C ω)
    (hC : Integrable C μ) :
    optimalMean d ≤ ∫ ω,C ω ∂μ := by
  have hp := ordinary_seed_perfect_ae μ P hint hperfect
  have hd : 0<d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hpt : ∀ᵐ ω ∂μ, optimalMean d ≤ C ω := by
    filter_upwards [hp,hMarg,hCost] with ω hω hm hc
    have hu : ∀ a : Fin d, eventualMass (H ω) a=1/(d:ℝ) := by
      intro a
      exact (hm a).trans (perfect_marginal_uniform (P ω) hω false (a.val:ZMod d))
    unfold optimalMean
    apply Real.tsum_le_of_sum_le
    · intro j
      unfold optimalTail
      positivity
    · intro s
      obtain ⟨N,hN⟩ := Finset.exists_nat_subset_range s
      calc
        _ ≤ ∑ j ∈ Finset.range N,optimalTail d j := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hN
          intro j _ _
          unfold optimalTail
          positivity
        _ ≤ ∑ j ∈ Finset.range N,tailMass (H ω) j :=
          Finset.sum_le_sum (fun j _ => tail_lower hd (H ω) hu j)
        _ ≤ C ω := hc N
  have hi := integral_mono_ae (integrable_const (optimalMean d)) hC hpt
  simpa using hi

/-- Equivalent frequently useful finite-mean API. A per-tape summable
local tail expectation is dominated by the actual global expected cost. -/
theorem ordinary_seed_expected_lower_tsum (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Ω → NSBehavior Bool Bool (ZMod d) (ZMod d))
    (H : Ω → HaltPrefix d) (C : Ω → ℝ)
    (hint : ∀ x y a b, Integrable (fun ω => (P ω).prob x y a b) μ)
    (hperfect : ∀ x y a b, b ≠ a+(if x && y then 1 else 0) →
      (∫ ω,(P ω).prob x y a b ∂μ)=0)
    (hMarg : ∀ᵐ ω ∂μ, ∀ a : Fin d,
      eventualMass (H ω) a = (P ω).left false (a.val : ZMod d))
    (hFinite : ∀ᵐ ω ∂μ, Summable (tailMass (H ω)))
    (hCost : ∀ᵐ ω ∂μ, (∑' j : ℕ,tailMass (H ω) j) ≤ C ω)
    (hC : Integrable C μ) :
    optimalMean d ≤ ∫ ω,C ω ∂μ := by
  have hp := ordinary_seed_perfect_ae μ P hint hperfect
  have hd : 0<d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hpt : ∀ᵐ ω ∂μ, optimalMean d ≤ C ω := by
    filter_upwards [hp,hMarg,hFinite,hCost] with ω hω hm hf hc
    have hu : ∀ a : Fin d, eventualMass (H ω) a=1/(d:ℝ) := by
      intro a
      exact (hm a).trans (perfect_marginal_uniform (P ω) hω false (a.val:ZMod d))
    exact (expected_lower hd (H ω) hu hf).trans hc
  have hi := integral_mono_ae (integrable_const (optimalMean d)) hC hpt
  simpa using hi

#print axioms ordinary_seed_expected_lower
#print axioms ordinary_seed_expected_lower_tsum
end OptimalModPR

