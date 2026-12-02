module
public import MomentLagrange
@[expose] public section
open Polynomial Finset BigOperators
namespace WangMomentSharp
noncomputable section
set_option linter.unusedSectionVars false
variable {I:Type*} [DecidableEq I]

def zeroNodes (s:Finset I):Finset (Option I):=
  insert none (s.map ⟨some,Option.some_injective I⟩)
def zeroValues (y:I→ℝ):Option I→ℝ:=fun o=>o.elim 0 y

lemma zeroValues_inj (y:I→ℝ)(hy:Function.Injective y)(h0:∀i,y i≠0):
    Function.Injective (zeroValues y):=by
  intro a b hab
  cases a with
  | none =>
    cases b with
    | none=>rfl
    | some i=>exact (h0 i hab.symm).elim
  | some i =>
    cases b with
    | none=>exact (h0 i hab).elim
    | some j=>exact congrArg some (hy hab)

lemma zeroNodes_card (s:Finset I):(zeroNodes s).card=s.card+1:=by
  simp [zeroNodes]

lemma nodeDen_zero (s:Finset I)(y:I→ℝ):
    nodeDen (zeroNodes s) (zeroValues y) none=(Lagrange.nodal s y).eval 0:=by
  rw [nodeDen,zeroNodes,Lagrange.eval_nodal]
  simp [zeroValues]

lemma nodeDen_some (s:Finset I)(y:I→ℝ)(i:I)(_hi:i∈s):
    nodeDen (zeroNodes s) (zeroValues y) (some i)=y i*nodeDen s y i:=by
  simp only [nodeDen,zeroNodes,zeroValues]
  rw [Finset.erase_insert_of_ne (by simp)]
  have he:(s.map (⟨some,Option.some_injective I⟩:I↪Option I)).erase (some i)=
      (s.erase i).map ⟨some,Option.some_injective I⟩:=by
    ext o
    cases o <;> simp
  rw [he,prod_insert (by simp),Finset.prod_map]
  simp

lemma lagrange_with_zero (s:Finset I)(y:I→ℝ)(hy:Function.Injective y)(h0:∀i,y i≠0)
    (P:ℝ[X])(hd:P.natDegree<s.card):
    P.eval 0/(Lagrange.nodal s y).eval 0+
      ∑i∈s,P.eval (y i)/(y i*nodeDen s y i)=0:=by
  have H:=lagrange_zero (zeroNodes s) (zeroValues y) (zeroValues_inj y hy h0) P (by rw [zeroNodes_card];omega)
  rw [zeroNodes,Finset.sum_insert (by simp),Finset.sum_map] at H
  -- Restore zeroNodes in denominator before simplifying the indexed terms.
  change P.eval 0/nodeDen (zeroNodes s) (zeroValues y) none+
    ∑i∈s,P.eval (y i)/nodeDen (zeroNodes s) (zeroValues y) (some i)=0 at H
  rw [nodeDen_zero s y] at H
  have hs:(∑i∈s,P.eval (y i)/nodeDen (zeroNodes s) (zeroValues y) (some i))=
      ∑i∈s,P.eval (y i)/(y i*nodeDen s y i):=by
    apply Finset.sum_congr rfl
    intro i hi
    rw [nodeDen_some s y i hi]
  rwa [hs] at H

lemma nodal_eval_zero_ne (s:Finset I)(y:I→ℝ)(h0:∀i,y i≠0):
    (Lagrange.nodal s y).eval 0≠0 :=
  Lagrange.eval_nodal_not_at_node (fun i _=>Ne.symm (h0 i))

lemma square_sub_X_factor (s:Finset I)(y:I→ℝ)(hy:Function.Injective y)(h0:∀i,y i≠0)
    (h:ℝ[X])(hz:h.eval 0=0)(hr:∀i∈s,(h.eval (y i))^2=y i):
    ∃ P:ℝ[X],h^2-X=X*Lagrange.nodal s y*P := by
  have hroot:X∣h^2-X:=by
    rw [← sub_zero (X:ℝ[X]),← C_0,Polynomial.dvd_iff_isRoot]
    simp [Polynomial.IsRoot,hz]
  obtain ⟨Q,hQ⟩:=hroot
  have hQ0:∀i∈s,Q.eval (y i)=0:=by
    intro i hi
    have he:=congrArg (Polynomial.eval (y i)) hQ
    simp only [eval_sub,eval_pow,eval_X,eval_mul,hr i hi,sub_self] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (h0 i)
  obtain ⟨P,hP⟩:=nodal_dvd_of_eval_zero s y hy Q hQ0
  exact ⟨P,by rw [hQ,hP,mul_assoc]⟩

lemma square_sub_X_factor_degree (s:Finset I)(y:I→ℝ)(h P:ℝ[X])(hz:h.eval 0=0)
    (he:h^2-X=X*Lagrange.nodal s y*P)(k:ℕ)(hk:1≤k)(hd:h.natDegree≤k):
    P.natDegree+s.card+1≤2*k:=by
  have hp0:h^2-X≠0:=by
    intro H
    have he:=congrArg (fun p:ℝ[X]=>p.derivative.eval 0) H
    rw [derivative_sub,derivative_pow,derivative_X] at he
    simp [hz] at he
  have hP:P≠0:=by
    intro H
    rw [H,mul_zero] at he
    exact hp0 he
  have hV:Lagrange.nodal s y≠0:=Lagrange.nodal_ne_zero
  have hdL:(h^2-X).natDegree≤2*k:=by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · exact (natDegree_pow_le).trans (by omega)
    · simp;omega
  rw [he,Polynomial.natDegree_mul' (mul_ne_zero (leadingCoeff_ne_zero.mpr (mul_ne_zero X_ne_zero hV)) (leadingCoeff_ne_zero.mpr hP)),
    mul_comm X (Lagrange.nodal s y), Polynomial.natDegree_mul_X hV, Lagrange.natDegree_nodal] at hdL
  omega

lemma square_sub_X_factor_zero (s:Finset I)(y:I→ℝ)(h P:ℝ[X])(hz:h.eval 0=0)
    (he:h^2-X=X*Lagrange.nodal s y*P):
    (Lagrange.nodal s y).eval 0*P.eval 0=(-1:ℝ):=by
  have H:=congrArg (fun p:ℝ[X]=>p.derivative.eval 0) he
  simp only [derivative_sub,derivative_pow,derivative_X,derivative_mul,eval_add,eval_sub,eval_mul,
    eval_pow,eval_X,eval_one,hz] at H
  norm_num at H
  linarith

lemma square_sub_X_factor_node (s:Finset I)(y:I→ℝ)(h P:ℝ[X])
    (he:h^2-X=X*Lagrange.nodal s y*P)(i:I)(hi:i∈s):
    y i*nodeDen s y i*P.eval (y i)=2*h.eval (y i)*h.derivative.eval (y i)-1:=by
  have H:=congrArg (fun p:ℝ[X]=>p.derivative.eval (y i)) he
  simp only [derivative_sub,derivative_pow,derivative_X,derivative_mul,eval_add,eval_sub,eval_mul,
    eval_pow,eval_X,eval_one,Lagrange.eval_nodal_at_node hi,nodeDen_deriv s y i hi] at H
  norm_num at H
  linarith
#print axioms lagrange_with_zero
#print axioms square_sub_X_factor_degree
#print axioms square_sub_X_factor_node
end
end WangMomentSharp
