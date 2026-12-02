module
public import QCMarked
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
@[expose] public section
open Finset Function
namespace QC
set_option linter.unusedSectionVars false

def weightSum {V : Type*} [Fintype V] (w f : V → ℕ) : ℕ :=
  ∑ v, w v * f v

theorem geometric_single (q : ℝ) (hq : 0<q) (hql : q<1) (w : ℕ) (hw : 0<w) :
    HasSum (fun k : ℕ => q^(w*k)) (1-q^w)⁻¹ := by
  simp_rw [pow_mul]
  exact hasSum_geometric_of_lt_one (by positivity) (pow_lt_one₀ hq.le hql (by omega))

theorem geometric_fin (q : ℝ) (hq : 0<q) (hql : q<1) (n : ℕ)
    (w : Fin n → ℕ) (hw : ∀ i, 0<w i) :
    HasSum (fun f : Fin n → ℕ => q^(weightSum w f))
      (∏ i : Fin n, (1-q^(w i))⁻¹) := by
  induction n with
  | zero =>
    classical
    simp [weightSum]
  | succ n ih =>
    have hs := geometric_single q hq hql (w 0) (hw 0)
    have ht := ih (fun i => w i.succ) (fun i => hw i.succ)
    have hp := hs.mul ht (hs.summable.mul_of_nonneg ht.summable
      (fun _ => by positivity) (fun _ => by positivity))
    let e : (Fin (n+1) → ℕ) ≃ ℕ × (Fin n → ℕ) := {
      toFun := fun f => (f 0, fun i => f i.succ)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := by intro f; ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
      right_inv := by intro p; ext <;> simp }
    have he := e.hasSum_iff.mpr hp
    simpa [e,weightSum,Fin.sum_univ_succ,Fin.prod_univ_succ,pow_add,Function.comp_def,mul_comm] using he

theorem geometric_all {V : Type*} [Fintype V] (q : ℝ) (hq : 0<q) (hql : q<1)
    (w : V→ℕ) (hw : ∀ i,0<w i) :
    HasSum (fun f : V→ℕ => q^(weightSum w f)) (∏ i:V,(1-q^(w i))⁻¹) := by
  classical
  let e := Fintype.equivFin V
  let h : (V→ℕ) ≃ (Fin (Fintype.card V)→ℕ) := {
    toFun := fun f i => f (e.symm i)
    invFun := fun f v => f (e v)
    left_inv := by intro f; ext v; simp
    right_inv := by intro f; ext i; simp }
  have hs := geometric_fin q hq hql _ (fun i => w (e.symm i)) (fun i => hw _)
  have hp := h.hasSum_iff.mpr hs
  convert hp using 1
  · ext f
    congr 1
    unfold weightSum
    exact Fintype.sum_equiv e _ _ (by intro i; simp [h])
  · exact Fintype.prod_equiv e _ _ (by intro i; simp)

end QC
