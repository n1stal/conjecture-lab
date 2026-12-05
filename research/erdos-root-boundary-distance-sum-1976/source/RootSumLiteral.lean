module
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
namespace Erdos1976RootSum
open Real Metric Set Polynomial Finset
open scoped BigOperators Classical

/-- Actual monic polynomial with the indicated root occurrences. -/
def rootPolynomial {n : ℕ} (a : Fin n→ℂ) : ℂ[X] :=
  ∏ i : Fin n, (X - C (a i))

theorem rootPolynomial_monic {n : ℕ} (a : Fin n→ℂ) :
    (rootPolynomial a).Monic := monic_prod_X_sub_C a Finset.univ

@[simp] theorem rootPolynomial_natDegree {n : ℕ} (a : Fin n→ℂ) :
    (rootPolynomial a).natDegree=n := by simp [rootPolynomial]

@[simp] theorem rootPolynomial_eval {n : ℕ} (a : Fin n→ℂ) (z : ℂ) :
    (rootPolynomial a).eval z= ∏ i : Fin n, (z - a i) := by
  simp [rootPolynomial,Polynomial.eval_prod]

theorem rootPolynomial_eval_norm {n : ℕ} (a : Fin n→ℂ) (z : ℂ) :
    ‖(rootPolynomial a).eval z‖=∏ i,‖z-a i‖ := by
  rw [rootPolynomial_eval,norm_prod]

theorem rootPolynomial_eval_root {n : ℕ} (a : Fin n→ℂ) (i : Fin n) :
    (rootPolynomial a).eval (a i)=0 := by
  rw [rootPolynomial_eval]
  exact prod_eq_zero (mem_univ i) (sub_self _)

/-- The literal modulus level and distance from an actual root to it. -/
def modulusLevel (P : ℂ[X]) (t : ℝ) : Set ℂ := {z:ℂ | ‖P.eval z‖=t}
def rootLevelDistance {n : ℕ} (a : Fin n→ℂ) (t : ℝ) (i : Fin n) : ℝ :=
  Metric.infDist (a i) (modulusLevel (rootPolynomial a) t)

theorem modulusLevel_closed (P : ℂ[X]) (t : ℝ) :
    IsClosed (modulusLevel P t) := by
  exact isClosed_eq P.continuous.norm continuous_const

theorem modulusLevel_nonempty {P : ℂ[X]} (hp : 0<P.natDegree) {t : ℝ} (ht : 0≤t) :
    (modulusLevel P t).Nonempty := by
  have hdeg : 0<(P-C (t:ℂ)).natDegree := by rwa [natDegree_sub_C]
  obtain ⟨z,hz⟩ := Complex.exists_root (natDegree_pos_iff_degree_pos.mp hdeg)
  have hpz : P.eval z=(t:ℂ) := by
    have he := hz.eq_zero
    simpa [sub_eq_zero] using he
  refine ⟨z,?_⟩
  change ‖P.eval z‖=t
  rw [hpz,Complex.norm_of_nonneg ht]

theorem rootLevelDistance_pos {n : ℕ} (hn : 0<n) (a : Fin n→ℂ) {t : ℝ} (ht : 0<t)
    (i : Fin n) : 0<rootLevelDistance a t i := by
  unfold rootLevelDistance
  apply ((modulusLevel_closed _ _).notMem_iff_infDist_pos
    (modulusLevel_nonempty (by simpa using hn) ht.le)).mp
  change ¬ ‖(rootPolynomial a).eval (a i)‖=t
  rw [rootPolynomial_eval_root,norm_zero]
  exact ne_of_lt ht

theorem rootLevelDistance_attained {n : ℕ} (hn : 0<n) (a : Fin n→ℂ)
    {t : ℝ} (ht : 0<t) :
    ∃ b : Fin n→ℂ,(∀i,‖b i-a i‖=rootLevelDistance a t i) ∧
      (∀i,(∏j,‖b i-a j‖)=t) := by
  have hE := modulusLevel_closed (rootPolynomial a) t
  have hne := modulusLevel_nonempty
    (P:=rootPolynomial a) (by simpa using hn) ht.le
  have h : ∀i:Fin n,∃ z∈modulusLevel (rootPolynomial a) t,
      Metric.infDist (a i) (modulusLevel (rootPolynomial a) t)=dist (a i) z :=
    fun i=>hE.exists_infDist_eq_dist hne (a i)
  choose b hb hbdis using h
  refine ⟨b,?_,?_⟩
  · intro i
    unfold rootLevelDistance
    rw [hbdis i,dist_comm,dist_eq_norm]
  · intro i
    rw [←rootPolynomial_eval_norm]
    exact hb i

end Erdos1976RootSum
