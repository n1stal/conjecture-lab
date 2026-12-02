module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
@[expose] public section
open Finset
open scoped BigOperators
namespace WangMomentSharp
variable {I:Type*} [Fintype I] [DecidableEq I]
noncomputable def pairTerm (y A:I→ℝ)(i j:I):ℝ:=
  if i=j then 0 else (1-y i)*(A i+A j)/(y i-y j)
omit [Fintype I] in
theorem pairTerm_sym (y A:I→ℝ)(hy:Function.Injective y)(i j:I):
    pairTerm y A i j+pairTerm y A j i=if i=j then 0 else -(A i+A j):=by
  by_cases h:i=j
  · subst j;simp [pairTerm]
  · have hn:y i-y j≠0:=sub_ne_zero.mpr (fun e=>h (hy e))
    have hn':y j-y i≠0:=sub_ne_zero.mpr (fun e=>h (hy e.symm))
    simp only [pairTerm,h,Ne.symm h,ite_false]
    field_simp
    ring
theorem sum_pairs (y A:I→ℝ)(hy:Function.Injective y):
    ∑i,∑j,pairTerm y A i j = -((Fintype.card I:ℝ)-1)*∑i,A i :=by
  let T:=∑i,∑j,pairTerm y A i j
  have hs:∑i,∑j,pairTerm y A j i=T:=by rw [Finset.sum_comm]
  have h:2*T=∑i,∑j,(if i=j then 0 else -(A i+A j)):=by
    simp only [←pairTerm_sym y A hy,Finset.sum_add_distrib]
    rw [hs]
    change 2*T=T+T
    ring
  have e:∑i,∑j,(if i=j then 0 else -(A i+A j))=
      -2*((Fintype.card I:ℝ)-1)*∑i,A i:=by
    have H(i j:I): (if i=j then 0 else -(A i+A j)) =
          -(A i+A j)+(if i=j then 2*A i else 0):=by
      by_cases he:i=j
      · subst j;simp;ring
      · simp [he]
    simp only [H,Finset.sum_add_distrib,Finset.sum_neg_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have hd:∑i,∑j,(if i=j then 2*A i else 0)=2*∑i,A i:=by
      simp [Finset.mul_sum]
    rw [hd]
    rw [←Finset.mul_sum]
    ring
  rw [e] at h
  change T=_
  linarith
omit [Fintype I] in
theorem endpoint_pair_zero (y A:I→ℝ)(e:I)(he:y e=1)(j:I):pairTerm y A e j=0:=by
  simp [pairTerm,he]
theorem weighted_split_sum (y m:I→ℝ)(a Q:ℝ)(e:I)
    (hy:Function.Injective y)(he:y e=1)
    (h:∀i≠e, m i*(a^2-y i)*(1-y i)/2+
      (∑j,pairTerm y (fun l=>m l*y l*(a^2-y l)) i j) ≤ Q*(a+1)/2):
    ∑ i,m i*(a^2-y i)*(1-y i) ≤
      ((Fintype.card I:ℝ)-1)*(Q*(a+1)+2*∑i,m i*y i*(a^2-y i)):=by
  let A:=fun l=>m l*y l*(a^2-y l)
  have hh:∀i, (m i*(a^2-y i)*(1-y i)/2+(∑j,pairTerm y A i j))≤
      if i=e then 0 else Q*(a+1)/2:=by
    intro i
    by_cases hi:i=e
    · subst i;simp [he,endpoint_pair_zero y A e he]
    · simpa [hi,A] using h i hi
  have H:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hh i)
  rw [Finset.sum_add_distrib,sum_pairs y A hy] at H
  have rhs:∑i,(if i=e then 0 else Q*(a+1)/2) =
       ((Fintype.card I:ℝ)-1)*(Q*(a+1)/2):=by
    classical
    have h(i:I):(if i=e then 0 else Q*(a+1)/2)=Q*(a+1)/2-(if i=e then Q*(a+1)/2 else 0):=by split <;> ring
    simp [h,Finset.sum_sub_distrib]
    ring
  rw [rhs,←Finset.sum_div] at H
  dsimp [A] at H
  nlinarith only [H]
#print axioms weighted_split_sum
end WangMomentSharp
