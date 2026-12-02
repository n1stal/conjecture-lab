module
public import QCMarkFactor
public import QCFactors
public import Mathlib.Data.Finset.Powerset
@[expose] public section
open Finset Function Polynomial
namespace QC
noncomputable section
set_option linter.unusedSectionVars false
variable {V:Type*} [Fintype V] [DecidableEq V]

lemma subset_nonempty_sum (A:Finset V) (z:ℝ) :
    ∑ B:{B:Finset V // B⊆A ∧ B.Nonempty},z^B.val.card=(1+z)^A.card-1 := by
  classical
  let T:=A.powerset.erase ∅
  have hEq : ∀B:Finset V, B∈T ↔ B⊆A ∧ B.Nonempty := by
    intro B; simp [T,Finset.nonempty_iff_ne_empty,and_comm]
  have h : (∑ B:{B:Finset V // B⊆A ∧ B.Nonempty},z^B.val.card) =
      ∑ B∈T,z^B.card := by
    symm
    exact Finset.sum_subtype T hEq _
  rw [h]
  have hsum : ((1+z):ℝ)^A.card = ∑ B∈A.powerset,z^B.card := by
    rw [←Finset.prod_const,Finset.prod_one_add]
    simp only [Finset.prod_const]
  rw [hsum]
  have hempty:(∅:Finset V)∈A.powerset:=by simp
  have hh:=Finset.sum_erase_add A.powerset (fun B:Finset V=>z^B.card) hempty
  change (∑ B∈T,z^B.card)+z^(∅:Finset V).card=_ at hh
  simp only [card_empty,pow_zero] at hh
  linarith

theorem part_factor_at_qInt (q:ℝ)(hq:0<q)(hql:q<1)(t:ℕ)
    (f:V→V)(a:PartType f) :
    (∑ B:MarkChoice f a,
      (q-1)^(B.val.card-1)*(qInt q t)^B.val.card/qInt q (partWeight f a))
      = qInt (q^(partWeight f a)) t := by
  classical
  let x:=qInt q t
  let s:=partWeight f a
  have hs:0<s:=partWeight_pos f a
  have hqI:0<qInt q s:=qInt_pos q hq hs
  have hq1:q-1≠0:=ne_of_lt (by linarith)
  have hD:(q-1)*qInt q s≠0:=mul_ne_zero hq1 hqI.ne'
  apply (mul_left_cancel₀ hD)
  calc
    _ = ∑ B:MarkChoice f a,((q-1)*x)^B.val.card := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro B _
      have hb:0<B.val.card:=Finset.card_pos.mpr B.property.2
      have hc:B.val.card-1+1=B.val.card:=by omega
      change (q-1)*qInt q s*((q-1)^(B.val.card-1)*x^B.val.card/qInt q s)=_
      field_simp [hqI.ne']
      rw [mul_pow]
      conv_rhs => rw [←hc,pow_succ,pow_succ]
      have hxpow:x^B.val.card=x^(B.val.card-1)*x:=by conv_lhs => rw [←hc,pow_succ]
      rw [hxpow]
      ring
    _ = (1+(q-1)*x)^s-1 := subset_nonempty_sum _ _
    _ = qInt (q^s) t*((q-1)*qInt q s) := by
      have h := qInt_qInt q hq hql s t hs
      have hn : 1-q^s≠0 := sub_ne_zero.mpr (ne_of_gt (pow_lt_one₀ hq.le hql hs.ne'))
      have hh := (div_eq_iff hn).mp h
      have hIs := qInt_mul_one_sub q s
      have hx : (1+(q-1)*x:ℝ) = 1-(1-q)*qInt q t := by dsimp [x];ring
      rw [hx]
      nlinarith [hh, hIs,
        congrArg (fun z:ℝ=>qInt (q^s) t*z) hIs]
    _ = _ := mul_comm _ _

#print axioms part_factor_at_qInt
end
end QC
