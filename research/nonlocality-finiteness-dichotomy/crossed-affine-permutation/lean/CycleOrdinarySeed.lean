module
public import CycleSolve
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section
noncomputable section
namespace FixedPermutation
open Equiv MeasureTheory
open scoped BigOperators MeasureTheory
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {C:Type}[Fintype C][Nonempty C][DecidableEq C]
variable {Ω:Type}[MeasurableSpace Ω]

/-- Ordinary probability seeds can even select an unbounded random
FINITE budget before any resources are queried. Once the seed is fixed,
the actual deterministic local trees use that finite labelled set.
Integrability of their finitely many joint cells is the usual
probabilistic simulation condition. No bound uniform in the seed is
needed for this necessity. History-dependent unbounded stopping,
which is a different model, is intentionally not included. -/
theorem arbitrary_seed_finite_necessary (T:Bool → Bool → Perm C)
    (μ:Measure Ω)[IsProbabilityMeasure μ](budget:Ω → ℕ)
    (P:(ω:Ω) → RawProtocol (budget ω) C)
    (hint:∀ x y a b,Integrable (fun ω => rawCell (P ω) x y a b) μ)
    (hzero:∀ x y a b,b≠T x y a → (∫ ω,rawCell (P ω) x y a b ∂μ)=0):
    ∃ r:ℕ,Finset.univ.gcd (orbLen (monodromy T))=2^r  :=  by
  have he (x y:Bool)(a b:C):
      ∀ᵐ ω ∂μ,b≠T x y a → rawCell (P ω) x y a b=0  :=  by
    by_cases hb:b≠T x y a
    · have hz:(fun ω => rawCell (P ω) x y a b)=ᵐ[μ] 0 := 
        (integral_eq_zero_iff_of_nonneg (fun ω => rawCell_nonneg (P ω) x y a b)
          (hint x y a b)).mp (hzero x y a b hb)
      filter_upwards [hz] with ω hw
      exact fun _ => hw
    · exact Filter.Eventually.of_forall (fun ω h => False.elim (hb h))
  have hall:∀ᵐ ω ∂μ,∀ x y a b,b≠T x y a → rawCell (P ω) x y a b=0  :=  by
    simp only [ae_all_iff]
    intro x y a b hb
    filter_upwards [he x y a b] with ω hω
    exact hω hb
  obtain ⟨ω,hw⟩ := hall.exists
  let Q := relabel (P ω) (fun x => gaugeA T x) (fun y => gaugeB T y)
  have hp:∀ x y t,rawB (P ω) y (rawPair (P ω) x y t)=T x y (rawA (P ω) x t)  :=  by
    intro x y t
    by_contra hb
    have hz := hw x y (rawA (P ω) x t) (rawB (P ω) y (rawPair (P ω) x y t)) hb
    have hpos := rawCell_pos_of_tape (P ω) x y t
    linarith
  have hQ:supportPerfect (monodromy T) Q  :=  by
    intro x y t
    change rawB (relabel (P ω) (fun x => gaugeA T x) (fun y => gaugeB T y)) y
        (rawPair (relabel (P ω) (fun x => gaugeA T x) (fun y => gaugeB T y)) x y t)=
      normalized (monodromy T) x y
        (rawA (relabel (P ω) (fun x => gaugeA T x) (fun y => gaugeB T y)) x t)
    rw [relabel_pair,relabel_B,relabel_A,hp,gauge_identity]
  obtain ⟨c,hc⟩ := support_integer_counts (monodromy T) Q hQ
  apply (orbit_integer_counts_iff (monodromy T)).mp
  refine ⟨budget ω,fun o => (c o:ℤ),?_⟩
  have hh := congrArg (fun k:ℕ => (k:ℤ)) hc
  simpa only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hh

theorem exact_arbitrary_seed_requires_dyadic_gcd (T:Bool → Bool → Perm C)
    (μ:Measure Ω)[IsProbabilityMeasure μ](budget:Ω → ℕ)
    (P:(ω:Ω) → RawProtocol (budget ω) C)
    (hint:∀ x y a b,Integrable (fun ω => rawCell (P ω) x y a b) μ)
    (hlaw:∀ x y a b,(∫ ω,rawCell (P ω) x y a b ∂μ)=tableCell T x y a b):
    ∃ r:ℕ,Finset.univ.gcd (orbLen (monodromy T))=2^r  :=  by
  apply arbitrary_seed_finite_necessary T μ budget P hint
  intro x y a b hb
  rw [hlaw,tableCell,ite_eq_right hb]

#print axioms arbitrary_seed_finite_necessary
#print axioms exact_arbitrary_seed_requires_dyadic_gcd
end FixedPermutation
