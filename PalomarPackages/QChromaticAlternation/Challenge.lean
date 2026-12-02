module
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
@[expose] public section
open Finset Function Polynomial
namespace QC
set_option linter.unusedSectionVars false
variable {V:Type*} [hF : Fintype V] [hD : DecidableEq V]
def qInt (q:ℝ) (d:ℕ) : ℝ := ∑ i∈range d,q^i
def qFactorial (q:ℝ) (d:ℕ) : ℝ := ∏ i∈Icc 1 d,qInt q i
noncomputable def properColorWeight (q:ℝ) (G:SimpleGraph V) (t:ℕ) : ℝ := by
  classical
  exact ∑ f:V→Fin t, if ∀a b,G.Adj a b→f a≠f b
    then q^(∑ v:V,((f v).val+1)) else 0


theorem strong_alternating_exists (G:SimpleGraph V) (j:ℕ) :
    ∃ p:ℤ[X], (∀ k:ℕ,0≤p.coeff k) ∧
      ∀ q:ℝ,0<q→q<1→∃ P:ℝ[X],
        (∀ t:ℕ,P.eval (qInt q t)=properColorWeight q G t) ∧
        (∀ P':ℝ[X],(∀ t:ℕ,P'.eval (qInt q t)=properColorWeight q G t)→P'=P) ∧
        p.eval₂ (Int.castRingHom ℝ) q =
          (-1:ℝ)^(Fintype.card V-j)*qFactorial q (Fintype.card V)*P.coeff j := by sorry

theorem normalized_qchromatic_bivariate (G:SimpleGraph V) :
    ∃ P:Polynomial (Polynomial ℤ),
      (∀ j k:ℕ,0≤(-1:ℤ)^(Fintype.card V-j)*(P.coeff j).coeff k) ∧
      ∀ q:ℝ,0<q→q<1→∀ t:ℕ,
        (P.map (eval₂RingHom (Int.castRingHom ℝ) q)).eval (qInt q t) =
          qFactorial q (Fintype.card V)*properColorWeight q G t := by sorry
end QC
