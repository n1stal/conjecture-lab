module
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section
namespace FulcherCoordinate
open Set Finset MvPolynomial
open scoped BigOperators
noncomputable section
universe u
variable {K : Type u} [Field K]
variable {E I : Type*} [Fintype E] [Fintype I]

/-- A finite collection of nonzero multivariate polynomials over a finite field
admits a common nonvanishing point, with nonzero coordinates, over one finite extension. -/
theorem simultaneous_nonvanishing (p:I→MvPolynomial E K) (hp:∀i,p i≠0) :
    ∃ T:IntermediateField K (AlgebraicClosure K), FiniteDimensional K T ∧
      ∃ t:E→T, (∀e,t e≠0) ∧
        ∀i, MvPolynomial.eval₂ (algebraMap K T) t (p i)≠0 := by
  classical
  let P:MvPolynomial E K := (∏e:E,X e)*(∏i:I,p i)
  have hn:P≠0 := mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun e _=>X_ne_zero _) (Finset.prod_ne_zero_iff.mpr fun i _=>hp i)
  let f:=algebraMap K (AlgebraicClosure K)
  have hm:map f P≠0 := by
    intro h
    exact hn ((map_injective f f.injective) (h.trans (map_zero _).symm))
  obtain ⟨v,hv⟩:∃ v:E→AlgebraicClosure K, eval v (map f P)≠0 := by
    by_contra! h
    apply hm
    exact MvPolynomial.funext (fun v=>by rw [h v,map_zero])
  let T:=IntermediateField.adjoin K (Set.range v)
  let t:E→T:=fun e=>⟨v e,IntermediateField.subset_adjoin K _ (Set.mem_range_self e)⟩
  let : Finite (Set.range v) := inferInstance
  have hdim:FiniteDimensional K T := inferInstance
  have hEval : eval₂ (algebraMap K T) t P≠0 := by
    intro hz
    apply hv
    have H := congrArg (algebraMap T (AlgebraicClosure K)) hz
    rw [map_zero,eval₂_comp_left] at H
    have he : (algebraMap T (AlgebraicClosure K)).comp (algebraMap K T)=f := rfl
    rw [he] at H
    exact (eval₂_eq_eval_map f v P).symm.trans H
  refine ⟨T,hdim,t,?_,?_⟩
  · intro e he
    apply hEval
    unfold P
    change eval₂Hom (algebraMap K T) t _ = 0
    rw [map_mul,map_prod,map_prod]
    have hz : (∏ a:E,eval₂Hom (algebraMap K T) t (X a))=0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ e)
      simpa using he
    rw [hz,zero_mul]
  · intro i hi
    apply hEval
    unfold P
    change eval₂Hom (algebraMap K T) t _ =0
    rw [map_mul,map_prod,map_prod]
    have hz : (∏ j:I,eval₂Hom (algebraMap K T) t (p j))=0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hi
    rw [hz,mul_zero]

#print axioms simultaneous_nonvanishing
end
end FulcherCoordinate
