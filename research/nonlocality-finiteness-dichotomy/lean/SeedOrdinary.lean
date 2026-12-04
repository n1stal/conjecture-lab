module
public import SimplexObstruction
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
@[expose] public section
noncomputable section

open scoped BigOperators MeasureTheory
open MeasureTheory FiniteQuantumNoUnit
namespace SimplexQuantum
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {n:ℕ}

/-- Arbitrary ordinary randomness and even an unbounded distribution of
finite preselected budgets: almost every fixed ordinary seed is some
finite deterministic compatible wiring. Measurability/integrability of
the finitely many actual cell probabilities is the usual requirement for
a probabilistic simulation. This is distinct from a resource-history
dependent stopping rule. -/
theorem FixedObstruction.no_ordinary_seed {L X Y U V Ω:Type}
    [Fintype U] [Fintype V] [MeasurableSpace Ω]
    {S:L→NSBehavior X Y U V} (h:FixedObstruction S n)
    (μ:Measure Ω) [IsProbabilityMeasure μ]
    (P:Ω→NSBehavior (Context n) (Context n) (Coord n) (Coord n))
    (hcompat:∀ᵐ ω ∂μ,LocalTreeCompatible S (P ω))
    (hint:∀ g h a b,Integrable (fun ω=>(P ω).prob g h a b) μ) :
    ¬(∀ g h a b,rdot (rayVector (basisLabel g a)) (rayVector (basisLabel h b))=0 →
       (∫ ω,(P ω).prob g h a b ∂μ)=0) := by
  intro hw
  have he (g h:Context n)(a b:Coord n) :
      ∀ᵐ ω ∂μ,rdot (rayVector (basisLabel g a)) (rayVector (basisLabel h b))=0 →
         (P ω).prob g h a b=0 := by
    by_cases ho:rdot (rayVector (basisLabel g a)) (rayVector (basisLabel h b))=0
    · have hzero : (fun ω=>(P ω).prob g h a b)=ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun ω=>(P ω).nonneg g h a b)
          (hint g h a b)).mp (hw g h a b ho)
      filter_upwards [hzero] with ω hω
      exact fun _=>hω
    · exact Filter.Eventually.of_forall (fun ω=>fun h=>False.elim (ho h))
  have hall : ∀ᵐ ω ∂μ,AvoidsOrth (P ω) := by
    simp only [AvoidsOrth,ae_all_iff]
    intro g h a b ho
    filter_upwards [he g h a b] with ω hω
    exact hω ho
  obtain ⟨ω,hc,hgood⟩ := (hcompat.and hall).exists
  exact (h.no_det (P ω) hc) hgood

#print axioms FixedObstruction.no_ordinary_seed
end SimplexQuantum
