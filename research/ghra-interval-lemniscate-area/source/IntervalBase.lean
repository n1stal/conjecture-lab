module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section
noncomputable section
namespace GhRaInterval2026
open Polynomial Finset MeasureTheory
open scoped BigOperators Classical ENNReal

/-- The monic Chebyshev normalization on the capacity-one interval. -/
def intervalQ (n : ℕ) : Polynomial ℂ :=
  C 2 * (Polynomial.Chebyshev.T ℂ (n:ℤ)).comp (C (1/2) * X)

/-- The ascending angular list of Chebyshev roots. -/
def angle {n:ℕ} (i:Fin n) : ℝ := (2*(i.val:ℝ)+1)*Real.pi/(2*(n:ℝ))

def offset {n:ℕ} (i:Fin n) : ℝ := 2*(1-Real.cos (angle i))

def baseRoot {n:ℕ} (i:Fin n) : ℂ := ((-2+offset i : ℝ):ℂ)

/-- Replace the first k roots by the left endpoint of the very same interval. -/
def movedRoot {n:ℕ} (k:ℕ) (i:Fin n) : ℂ :=
  if i.val<k then -2 else baseRoot i

/-- Actual monic polynomial associated with the finite multiset of roots. -/
def rootPolynomial {n:ℕ} (a:Fin n→ℂ) : Polynomial ℂ :=
  ∏ i : Fin n, (X - C (a i))

def movedIndices (n k:ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i=>i.val<k)

def endpointPolynomial (n k:ℕ) : Polynomial ℂ :=
  rootPolynomial (@movedRoot n k)

def unitSet (P:Polynomial ℂ) : Set ℂ := {z|‖P.eval z‖<1}

def unitArea (P:Polynomial ℂ) : ℝ := (volume (unitSet P)).toReal

def intervalRoot (z:ℂ) : Prop := ∃ x:ℝ, -2≤x ∧ x≤2 ∧ z=(x:ℂ)

/-- Product formula, with all multiplicities retained. -/
theorem rootPolynomial_eval {n:ℕ} (a:Fin n→ℂ) (z:ℂ) :
    (rootPolynomial a).eval z = ∏ i : Fin n, (z - a i) := by
  simp [rootPolynomial,Polynomial.eval_prod]

theorem rootPolynomial_norm {n:ℕ} (a:Fin n→ℂ) (z:ℂ) :
    ‖(rootPolynomial a).eval z‖ = ∏ i : Fin n, ‖z - a i‖ := by
  rw [rootPolynomial_eval, norm_prod]

theorem rootPolynomial_monic {n:ℕ} (a:Fin n→ℂ) : (rootPolynomial a).Monic := by
  exact monic_prod_X_sub_C a Finset.univ

theorem rootPolynomial_degree {n:ℕ} (a:Fin n→ℂ) :
    (rootPolynomial a).natDegree=n := by
  simp [rootPolynomial]

theorem rootPolynomial_roots {n:ℕ} (a:Fin n→ℂ) {z:ℂ}
    (hz:(rootPolynomial a).IsRoot z) : ∃ i,z=a i := by
  change (rootPolynomial a).eval z=0 at hz
  rw [rootPolynomial_eval] at hz
  obtain ⟨i,_,hi⟩:=Finset.prod_eq_zero_iff.mp hz
  exact ⟨i,sub_eq_zero.mp hi⟩

theorem intervalRoot_norm {a:ℂ} (h:intervalRoot a) : ‖a‖≤2 := by
  obtain ⟨x,hx,hy,rfl⟩:=h
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact abs_le.mpr ⟨hx,hy⟩

theorem unitSet_rootPolynomial_subset {n:ℕ} {a:Fin n→ℂ}
    (h:∀i,intervalRoot (a i)) :
    unitSet (rootPolynomial a)⊆Metric.ball 0 3 := by
  intro z hz
  change ‖(rootPolynomial a).eval z‖<1 at hz
  rw [rootPolynomial_norm] at hz
  by_contra hnot
  have hz3:3≤‖z‖:=by simpa [Metric.mem_ball,dist_zero_right] using hnot
  have hprod : (∏ i:Fin n,(1:ℝ)) ≤ ∏ i,‖z-a i‖ := by
    apply Finset.prod_le_prod₀
    · intro i _
      norm_num
    · intro i _
      have ht:‖z‖≤‖z-a i‖+‖a i‖:=by
        simpa only [sub_add_cancel] using norm_add_le (z-a i) (a i)
      linarith [intervalRoot_norm (h i)]
  simp only [Finset.prod_const_one] at hprod
  linarith

end GhRaInterval2026
