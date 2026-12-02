module
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
@[expose] public section
open Polynomial Finset BigOperators
namespace WangMomentSharp
noncomputable section
set_option linter.unusedSectionVars false
variable {I:Type*} [DecidableEq I]

def nodeDen (s:Finset I)(y:I→ℝ)(i:I):ℝ :=
  ∏ j ∈ s.erase i, (y i - y j)

lemma nodeDen_ne_zero (s:Finset I)(y:I→ℝ)(hy:Function.Injective y)(i:I):
    nodeDen s y i≠0:=by
  unfold nodeDen
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (fun h=>(mem_erase.mp hj).1 (hy h).symm)

lemma nodeDen_deriv (s:Finset I)(y:I→ℝ)(i:I)(hi:i∈s):
    (Lagrange.nodal s y).derivative.eval (y i)=nodeDen s y i:=by
  rw [Lagrange.eval_nodal_derivative_eval_node_eq hi,Lagrange.eval_nodal]
  rfl

lemma lagrange_zero (s:Finset I)(y:I→ℝ)(hy:Function.Injective y)(P:ℝ[X])
    (hd:P.natDegree<s.card-1):
    ∑ i∈s,P.eval (y i)/nodeDen s y i=0:=by
  have hp:P.degree<(s.card:WithBot ℕ):=by
    apply lt_of_le_of_lt degree_le_natDegree
    have H:P.natDegree<s.card:=by omega
    exact_mod_cast H
  have h:=Lagrange.coeff_eq_sum (s:=s) (v:=y) hy.injOn hp
  rw [coeff_eq_zero_of_natDegree_lt hd] at h
  simpa [nodeDen] using h.symm

lemma nodal_dvd_of_eval_zero (s:Finset I)(y:I→ℝ)(hy:Function.Injective y)(P:ℝ[X])
    (h:∀i∈s,P.eval (y i)=0):Lagrange.nodal s y∣P:=by
  induction s using Finset.induction_on generalizing P with
  | empty=>simp
  | insert i s hi ih=>
    have hroot:X - C (y i)∣P:=Polynomial.dvd_iff_isRoot.mpr (h i (mem_insert_self _ _))
    obtain ⟨Q,hQ⟩:=hroot
    have hQ0:∀j∈s,Q.eval (y j)=0:=by
      intro j hj
      have H:=h j (mem_insert_of_mem hj)
      rw [hQ,eval_mul,eval_sub,eval_X,eval_C] at H
      exact (mul_eq_zero.mp H).resolve_left (sub_ne_zero.mpr (fun e=>hi (hy e ▸ hj)))
    obtain ⟨W,hW⟩:=ih Q hQ0
    use W
    rw [hQ,hW,Lagrange.nodal_insert_eq_nodal hi,mul_assoc]

lemma moment_poly_annihilate (s:Finset I)(y w:I→ℝ)(k:ℕ)
    (hm:∀j:ℕ,j<k→∑i∈s,w i*(y i)^j=0)(p:ℝ[X])(hp:p.natDegree<k):
    ∑i∈s,w i*p.eval (y i)=0:=by
  simp_rw [eval_eq_sum_range' hp,mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j hj
  have he:(∑i∈s,w i*(p.coeff j*(y i)^j))=p.coeff j*(∑i∈s,w i*(y i)^j):=by
    rw [mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [he,hm j (mem_range.mp hj),mul_zero]

lemma moment_weights_zero (s:Finset I)(y w:I→ℝ)(hy:Function.Injective y)
    (hm:∀j:ℕ,j<s.card→∑i∈s,w i*(y i)^j=0):∀i∈s,w i=0:=by
  intro i hi
  have hd:(Lagrange.basis s y i).natDegree<s.card:=by
    rw [Lagrange.natDegree_basis hy.injOn hi]
    have:=card_pos.mpr ⟨i,hi⟩
    omega
  have H:=moment_poly_annihilate s y w s.card hm (Lagrange.basis s y i) hd
  rw [Finset.sum_eq_single i] at H
  · rwa [Lagrange.eval_basis_self hy.injOn hi,mul_one] at H
  · intro j hj hji
    rw [Lagrange.eval_basis_of_ne hji.symm hj,mul_zero]
  · exact fun h=>(h hi).elim

lemma affine_moment_weights (s:Finset I)(y w:I→ℝ)(hy:Function.Injective y)(k:ℕ)
    (hs:s.card=k+2)(hm:∀j:ℕ,j<k→∑i∈s,w i*(y i)^j=0)
    (p q:I)(hp:p∈s)(hq:q∈s)(hpq:p≠q):
    ∃ α β:ℝ,∀i∈s,w i*nodeDen s y i=α*y i+β := by
  let α:ℝ:=(w p*nodeDen s y p-w q*nodeDen s y q)/(y p-y q)
  let β:ℝ:=w p*nodeDen s y p-α*y p
  let P:ℝ[X]:=C α*X+C β
  have hpP:P.eval (y p)=w p*nodeDen s y p:=by simp [P,β]
  have hqP:P.eval (y q)=w q*nodeDen s y q:=by
    simp [P,β]
    dsimp [α]
    field_simp [sub_ne_zero.mpr (hy.ne hpq)]; ring
  let d:I→ℝ:=fun i=>w i-P.eval (y i)/nodeDen s y i
  have hdp:d p=0:=by simp [d,hpP,nodeDen_ne_zero s y hy p]
  have hdq:d q=0:=by simp [d,hqP,nodeDen_ne_zero s y hy q]
  have hdM(j:ℕ)(hj:j<k):∑i∈s,d i*(y i)^j=0:=by
    have hdP:P.natDegree≤1:=by
      dsimp [P]
      apply (natDegree_add_le _ _).trans
      apply max_le
      · exact (natDegree_mul_le.trans (by simp))
      · simp
    have hd:(P*X^j).natDegree<s.card-1:=by
      have hh:=natDegree_mul_le (p:=P) (q:=X^j)
      rw [natDegree_X_pow] at hh
      omega
    have H:=lagrange_zero s y hy (P*X^j) hd
    simp only [eval_mul,eval_pow,eval_X] at H
    simp only [d,sub_mul,Finset.sum_sub_distrib,hm j hj,zero_sub]
    have he:(∑i∈s,P.eval (y i)/nodeDen s y i*(y i)^j)=
        ∑i∈s,P.eval (y i)*(y i)^j/nodeDen s y i:=by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [he,H,neg_zero]
  let t:Finset I:=(s.erase p).erase q
  have hqt:q∈s.erase p:=mem_erase.mpr ⟨hpq.symm,hq⟩
  have ht:t.card=k:=by dsimp [t];rw [card_erase_of_mem hqt,card_erase_of_mem hp,hs];omega
  have hmt:∀j:ℕ,j<t.card→∑i∈t,d i*(y i)^j=0:=by
    intro j hj
    rw [ht] at hj
    have H:=hdM j hj
    rw [←Finset.sum_erase_add _ _ hp,hdp,zero_mul,add_zero] at H
    rw [←Finset.sum_erase_add _ _ hqt,hdq,zero_mul,add_zero] at H
    exact H
  have hz:=moment_weights_zero t y d hy hmt
  refine ⟨α,β,?_⟩
  intro i hi
  have hd:d i=0:=by
    by_cases hip:i=p
    · simpa [hip] using hdp
    by_cases hiq:i=q
    · simpa [hiq] using hdq
    exact hz i (mem_erase.mpr ⟨hiq,mem_erase.mpr ⟨hip,hi⟩⟩)
  dsimp [d] at hd
  have hh: w i=P.eval (y i)/nodeDen s y i:=sub_eq_zero.mp hd
  have H: w i*nodeDen s y i=P.eval (y i):=(eq_div_iff (nodeDen_ne_zero s y hy i)).mp hh
  simpa [P] using H

#print axioms lagrange_zero
#print axioms nodal_dvd_of_eval_zero
#print axioms affine_moment_weights
end
end WangMomentSharp
