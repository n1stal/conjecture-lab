module
public import NPGenericCert
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Finiteness
@[expose] public section
namespace PureMulti
open Finset Matrix Classical Polynomial
noncomputable section
universe u
variable {K:Type u}[Field K]

theorem ipEval_map {R S:Type*}[Ring R][Ring S](f:R→+*S)(x:R)(p:List ℤ):
    f (ipEval x p)=ipEval (f x) p := by
  induction p with
  | nil=>simp [ipEval]
  | cons a p ih=>simp [ipEval,ih]

theorem ipEval_X_ne_zero (p:List ℤ)(h:p[p.length-1]?.getD 0=1 ∨ p[p.length-1]?.getD 0= -1) :
    ipEval (Polynomial.X:K[X]) p≠0 := by
  intro hz
  have hc:=ipEval_coeff (K:=K) p (p.length-1)
  rw [hz,Polynomial.coeff_zero] at hc
  rcases h with h|h <;> rw [h] at hc <;> norm_num at hc

abbrev GoodTriple := {t:Fin 9×Fin 9×Fin 9 // t.1<t.2.1 ∧ t.2.1<t.2.2 ∧ ¬npBad {t.1,t.2.1,t.2.2}}

def detList (t:GoodTriple):List ℤ:=npGenDet t.val.1 t.val.2.1 t.val.2.2

theorem detList_ne_zero (t:GoodTriple):ipEval (Polynomial.X:K[X]) (detList t)≠0 :=
  ipEval_X_ne_zero _ (npGenCoeff_cert _ _ _ t.property.1 t.property.2.1 t.property.2.2)

theorem generic_np_extension : ∃ T:IntermediateField K (AlgebraicClosure K), FiniteDimensional K T ∧
    ∃ x:T,∀ S:Finset (Fin 9),(blockRestriction (npGeneric x) S).rank=2*npRank S := by
  let A:=AlgebraicClosure K
  let p:A[X] := ∏t:GoodTriple,ipEval Polynomial.X (detList t)
  have hp:p≠0:=Finset.prod_ne_zero_iff.mpr (fun t _=>detList_ne_zero t)
  obtain ⟨x,hx⟩ : ∃x:A,p.eval x≠0:=by
    by_contra! h
    apply hp
    exact Polynomial.funext (fun x=>by rw [h x,Polynomial.eval_zero])
  have hd:∀t:GoodTriple,ipEval x (detList t)≠0:=by
    intro t ht
    apply hx
    have he : p.eval x = ∏t:GoodTriple,ipEval x (detList t):=by
      rw [Polynomial.eval_prod]
      apply Finset.prod_congr rfl
      intro t _
      have h:=ipEval_map (Polynomial.evalRingHom x) (Polynomial.X:A[X]) (detList t)
      simpa using h
    rw [he]
    exact Finset.prod_eq_zero (Finset.mem_univ t) ht
  let T:=IntermediateField.adjoin K ({x}:Set A)
  have hT:FiniteDimensional K T:=inferInstance
  let z:T:=⟨x,IntermediateField.subset_adjoin K _ (Set.mem_singleton x)⟩
  have hz:∀t:GoodTriple,ipEval z (detList t)≠0:=by
    intro t h
    have hh:=congrArg T.val.toRingHom h
    rw [map_zero,ipEval_map] at hh
    exact hd t hh
  refine ⟨T,hT,z,?_⟩
  intro S
  apply block_rank_from_triples (npGeneric z) ?_ ?_ S
  · intro i j k hi hj hb
    exact npGenTriple_good z i j k hi hj hb (hz ⟨(i,j,k),hi,hj,hb⟩)
  · exact npGenTriple_bad z

#print axioms generic_np_extension
end
end PureMulti
