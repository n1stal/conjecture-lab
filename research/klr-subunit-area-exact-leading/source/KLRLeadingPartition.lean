module
public import KLRLeadingJacobian
public import KLRBase
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.MeasureTheory.Measure.NullMeasurable

@[expose] public section
noncomputable section

namespace KLR2025
open Polynomial Complex MeasureTheory Set Filter
open scoped BigOperators Classical ENNReal Function

/-- A countable, disjoint measurable partition of the regular source of a
polynomial, on each piece of which the polynomial is one-to-one. -/
theorem leading_polynomial_partition (P : Polynomial ℂ) (t : ℝ) :
    ∃ B : ℕ → Set ℂ,
      (∀ j, MeasurableSet (B j)) ∧
      Pairwise (Disjoint on B) ∧
      (⋃ j, B j) = {z | ‖P.eval z‖ < t ∧ P.derivative.eval z ≠ 0} ∧
      (∀ j, Set.InjOn P.eval (B j)) := by
  classical
  let R : Set ℂ := {z | ‖P.eval z‖ < t ∧ P.derivative.eval z ≠ 0}
  have hR : IsOpen R := by
    change IsOpen ({z : ℂ | ‖P.eval z‖ < t} ∩
      (P.derivative.eval ⁻¹' ({0} : Set ℂ)ᶜ))
    exact (isOpen_lt P.continuous.norm continuous_const).inter
      (isClosed_singleton.isOpen_compl.preimage P.derivative.continuous)
  let I := {U : Set ℂ // IsOpen U ∧ U ⊆ R ∧ Set.InjOn P.eval U}
  haveI : Nonempty I := ⟨⟨∅,isOpen_empty,empty_subset _,by simp⟩⟩
  have hcover : R ⊆ ⋃ i : I, (i : Set ℂ) := by
    intro z hz
    obtain ⟨U,hU,hzU,hinj⟩ := polynomial_locally_injOn P hz.2
    let i : I := ⟨U∩R,hU.inter hR,inter_subset_right,hinj.mono inter_subset_left⟩
    exact mem_iUnion.mpr ⟨i,hzU,hz⟩
  obtain ⟨f,hf⟩ := (HereditarilyLindelofSpace.isLindelof R).indexed_countable_subcover
    (fun i : I => (i : Set ℂ)) (fun i => i.prop.1) hcover
  let U : ℕ → Set ℂ := fun j => (f j : Set ℂ)
  let B := disjointed U
  have hUR : (⋃ j, U j) = R := by
    apply Subset.antisymm
    · exact iUnion_subset fun j => (f j).prop.2.1
    · exact hf
  refine ⟨B,?_,disjoint_disjointed U,?_,?_⟩
  · exact MeasurableSet.disjointed fun j => (f j).prop.1.measurableSet
  · change (⋃ j, disjointed U j) = R
    rw [iUnion_disjointed,hUR]
  · intro j
    exact (f j).prop.2.2.mono (disjointed_subset _ _)

/-- Critical points and their images are finite, for every nonconstant
actual complex polynomial. -/
theorem leading_critical_finite (P : Polynomial ℂ) (hP : 0 < P.natDegree) :
    {z : ℂ | P.derivative.eval z = 0}.Finite := by
  exact Polynomial.finite_setOfPred_isRoot
    (Polynomial.derivative_ne_zero.mpr hP.ne')

theorem leading_critical_values_finite (P : Polynomial ℂ) (hP : 0 < P.natDegree) :
    {w : ℂ | ¬ RegularValue P w}.Finite := by
  classical
  apply ((leading_critical_finite P hP).image P.eval).subset
  intro w hw
  simp only [mem_setOf_eq,RegularValue,not_forall,not_imp,not_not] at hw
  obtain ⟨z,hz,hd⟩ := hw
  exact ⟨z,hd,hz⟩

theorem leading_regular_ae (P : Polynomial ℂ) (hP : 0 < P.natDegree) :
    ∀ᵐ w : ℂ ∂volume, RegularValue P w := by
  rw [ae_iff]
  exact (leading_critical_values_finite P hP).measure_zero _

end KLR2025
