module
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
@[expose] public section
open Finset Polynomial
namespace QC
variable {I J:Type*} [Fintype I] [Fintype J]

noncomputable def numeratorCleared {K:Type*} [Fintype K]
    (p d:K→ℝ[X]) : ℝ[X] := by
  classical
  exact ∑ k:K,p k * ∏ l∈univ.erase k,d l

theorem eval_cleared {K:Type*} [Fintype K] (p d:K→ℝ[X]) (q:ℝ)
    (hn:∀k,(d k).eval q≠0) :
    (numeratorCleared p d).eval q =
      (∏ k:K,(d k).eval q) * ∑ k:K,(p k).eval q/(d k).eval q := by
  classical
  unfold numeratorCleared
  change (evalRingHom q) (∑ k:K,p k * ∏ l∈univ.erase k,d l) = _
  simp [map_sum,map_mul,map_prod,mul_sum]
  apply sum_congr rfl
  intro k _
  have hp : (∏ l∈univ.erase k, (d l).eval q) * (d k).eval q =
      ∏ l:K,(d l).eval q := prod_erase_mul _ _ (mem_univ k)
  rw [←hp]
  field_simp [hn k]

theorem rational_sum_extend (p d:I→ℝ[X]) (r s:J→ℝ[X])
    (hsmall:∀q:ℝ,0<q→q<1→
      (∀i,(d i).eval q≠0) ∧ (∀j,(s j).eval q≠0) ∧
        (∑ i,(p i).eval q/(d i).eval q) = ∑ j,(r j).eval q/(s j).eval q)
    (q:ℝ) (hd:∀i,(d i).eval q≠0) (hs:∀j,(s j).eval q≠0) :
    (∑ i,(p i).eval q/(d i).eval q) = ∑ j,(r j).eval q/(s j).eval q := by
  classical
  let P := numeratorCleared p d * ∏ j,s j
  let Q := numeratorCleared r s * ∏ i,d i
  have hPQ:P=Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Ioo_infinite (show (0:ℝ)<1 by norm_num)).mono
    intro t ht
    obtain ⟨hd0,hs0,h⟩:=hsmall t ht.1 ht.2
    change P.eval t = Q.eval t
    simp only [P,Q,eval_mul,eval_prod,eval_cleared _ _ _ hd0,eval_cleared _ _ _ hs0]
    rw [h]
    ring
  have he := congrArg (fun P:ℝ[X]=>P.eval q) hPQ
  simp only [P,Q,eval_mul,eval_prod,eval_cleared _ _ _ hd,eval_cleared _ _ _ hs] at he
  have hD : (∏ i,(d i).eval q)≠0 := prod_ne_zero_iff.mpr (fun i _=>hd i)
  have hS : (∏ j,(s j).eval q)≠0 := prod_ne_zero_iff.mpr (fun j _=>hs j)
  apply mul_left_cancel₀ (mul_ne_zero hD hS)
  calc
    _ = (∏ i,(d i).eval q) * (∑ i,(p i).eval q/(d i).eval q) * ∏ j,(s j).eval q := by ring
    _ = _ := he
    _ = _ := by ring
end QC
