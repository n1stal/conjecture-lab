module
public import WagnerSOSCoeff
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Wagner
open Finset MvPolynomial
variable {E:Type*} [Fintype E] [DecidableEq E]

noncomputable def fullForestPoly (cycle:Finset E→Prop) [DecidablePred cycle] :
    MvPolynomial E ℤ :=
  ∑ A∈(univ:Finset E).powerset, monomial (expo A) (fval cycle A)

omit [Fintype E] in
theorem expo_insert {A:Finset E}{a:E}(h:a∉A) :
    expo (insert a A)=Finsupp.single a 1+expo A := by
  ext x
  simp only [expo_apply,Finsupp.add_apply,mem_insert,Finsupp.single_apply]
  by_cases hx:x=a
  · subst x; simp [h]
  · simp [hx,Ne.symm hx]

omit [Fintype E] in
theorem mono_insert {A:Finset E}{a:E}(h:a∉A)(c:ℤ) :
    monomial (expo (insert a A)) c = X a * monomial (expo A) c := by
  rw [expo_insert h,X,monomial_mul_monomial,one_mul]

theorem efAvoid_notMem (e f:E) : e∉efAvoid e f ∧ f∉efAvoid e f := by
  simp [efAvoid]

theorem forest_expansion (cycle:Finset E→Prop) [DecidablePred cycle] {e f:E}(hef:e≠f) :
    fullForestPoly cycle =
      forestPoly cycle e f ∅ + X e*forestPoly cycle e f {e} +
        X f*forestPoly cycle e f {f} + X e*X f*forestPoly cycle e f {e,f} := by
  classical
  let U:=efAvoid e f
  have he : e∉U := (efAvoid_notMem e f).1
  have hf : f∉U := (efAvoid_notMem e f).2
  have hU : insert e (insert f U)=univ := by
    ext x; simp [U,efAvoid]; tauto
  have hef' : e∉insert f U := by simp [hef,he]
  unfold fullForestPoly
  rw [←hU,sum_powerset_insert hef',sum_powerset_insert hf,sum_powerset_insert hf,forestPoly,forestPoly,forestPoly,forestPoly]
  have h0 : (∑ A∈U.powerset, monomial (expo A) (fval cycle A)) =
      ∑ A∈U.powerset, monomial (expo A) (fval cycle (A∪∅)) := by simp
  have hf' : (∑ A∈U.powerset, monomial (expo (insert f A)) (fval cycle (insert f A))) =
      X f*(∑ A∈U.powerset, monomial (expo A) (fval cycle (A∪{f}))) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro A hA
    have hfa : f∉A := fun h=>hf (mem_powerset.mp hA h)
    rw [mono_insert hfa]
    simp
  have he' : (∑ A∈U.powerset, monomial (expo (insert e A)) (fval cycle (insert e A))) =
      X e*(∑ A∈U.powerset, monomial (expo A) (fval cycle (A∪{e}))) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro A hA
    have hea : e∉A := fun h=>he (mem_powerset.mp hA h)
    rw [mono_insert hea]
    simp
  have hef'' : (∑ A∈U.powerset, monomial (expo (insert e (insert f A))) (fval cycle (insert e (insert f A)))) =
      X e*X f*(∑ A∈U.powerset, monomial (expo A) (fval cycle (A∪{e,f}))) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro A hA
    have hea : e∉A := fun h=>he (mem_powerset.mp hA h)
    have hfa : f∉A := fun h=>hf (mem_powerset.mp hA h)
    have hfea : e∉insert f A := by simp [hef,hea]
    rw [mono_insert hfea,mono_insert hfa,mul_assoc]
    simp
  change (_+_)+(_+_)=_
  rw [h0,hf',he',hef'']
  ring

theorem forest_derivative_zero (cycle:Finset E→Prop) [DecidablePred cycle]
    (e f:E)(T:Finset E){x:E}(hx:x∉efAvoid e f) :
    pderiv x (forestPoly cycle e f T)=0 := by
  classical
  rw [forestPoly,map_sum]
  apply sum_eq_zero
  intro A hA
  have hna : x∉A := fun h=>hx (mem_powerset.mp hA h)
  simp [pderiv_monomial,hna]

theorem rayleigh_source (cycle:Finset E→Prop) [DecidablePred cycle] {e f:E}(hef:e≠f) :
    rayleigh cycle e f =
      pderiv e (fullForestPoly cycle)*pderiv f (fullForestPoly cycle) -
      fullForestPoly cycle * pderiv e (pderiv f (fullForestPoly cycle)) := by
  classical
  rw [forest_expansion cycle hef]
  have he := (efAvoid_notMem e f).1
  have hf := (efAvoid_notMem e f).2
  simp [Derivation.leibniz,forest_derivative_zero cycle e f _ he,
    forest_derivative_zero cycle e f _ hf,pderiv_X_of_ne hef,
    pderiv_X_of_ne (Ne.symm hef)]
  unfold rayleigh
  ring

#print axioms coeffL_eq
#print axioms coeffR_eq
#print axioms rayleigh_source
end Wagner
