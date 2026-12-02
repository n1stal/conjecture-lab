module
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
@[expose] public section
open Finset Polynomial
namespace QC

def qInt (q:ℝ) (d:ℕ) : ℝ := ∑ i∈range d,q^i
def qFactorial (q:ℝ) (d:ℕ) : ℝ := ∏ i∈Icc 1 d,qInt q i
noncomputable def qIntPoly (d:ℕ) : ℕ[X] := ∑ i∈range d, X^i

theorem qInt_pos (q:ℝ) (hq:0<q) {d:ℕ} (hd:0<d) : 0<qInt q d := by
  unfold qInt
  apply sum_pos'
  · intro i _
    positivity
  · exact ⟨0,mem_range.mpr hd,by simp⟩

theorem qInt_mul_one_sub (q:ℝ) (d:ℕ) :
    (1-q)*qInt q d=1-q^d := by
  induction d with
  | zero => simp [qInt]
  | succ d ih =>
    rw [qInt, sum_range_succ]
    change (1-q)*(qInt q d+q^d)=_
    rw [mul_add,ih,pow_succ]
    ring

theorem qIntPoly_eval (d:ℕ) (q:ℝ) :
    (qIntPoly d).eval₂ (Nat.castRingHom ℝ) q = qInt q d := by
  unfold qIntPoly qInt
  change (eval₂RingHom (Nat.castRingHom ℝ) q) _ = _
  simp [map_sum]

theorem qInt_qInt (q:ℝ) (hq:0<q) (hql:q<1) (d t:ℕ) (hd:0<d) :
    (1-(1-(1-q)*qInt q t)^d)/(1-q^d) = qInt (q^d) t := by
  have hn : 1-q^d≠0 := sub_ne_zero.mpr (ne_of_gt (pow_lt_one₀ hq.le hql (by omega)))
  rw [qInt_mul_one_sub,sub_sub_cancel]
  apply (div_eq_iff hn).mpr
  rw [mul_comm, qInt_mul_one_sub,←pow_mul,←pow_mul,mul_comm]
end QC
