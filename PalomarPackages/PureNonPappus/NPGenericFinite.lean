module
public import NPGenericSpecialize
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
@[expose] public section
namespace PureMulti
open Finset Matrix Polynomial
noncomputable section

theorem ipEval_degree_le {K:Type*}[Field K](p:List ℤ) :
    (ipEval (Polynomial.X:K[X]) p).natDegree ≤ p.length := by
  induction p with
  | nil => simp [ipEval]
  | cons a p ih =>
    simp only [ipEval,List.length_cons]
    apply Polynomial.natDegree_add_le_of_degree_le
    · rw [←Polynomial.C_eq_intCast,Polynomial.natDegree_C]
      omega
    · exact (Polynomial.natDegree_mul_le).trans (by rw [Polynomial.natDegree_X];omega)

theorem npGenDet_length : ∀i j k:Fin 9, (npGenDet i j k).length≤13 := by decide +kernel

theorem generic_np_of_card {K:Type*}[Field K][Fintype K](hcard:9477<Fintype.card K) :
    ∃x:K,∀S:Finset (Fin 9),(blockRestriction (npGeneric x) S).rank=2*npRank S := by
  classical
  let p:K[X]:=∏t:GoodTriple,ipEval Polynomial.X (detList t)
  have hp:p≠0:=Finset.prod_ne_zero_iff.mpr (fun t _=>detList_ne_zero t)
  have hgt:Fintype.card GoodTriple≤729:=by
    have h:=Fintype.card_le_of_injective (Subtype.val:GoodTriple→Fin 9×Fin 9×Fin 9) Subtype.val_injective
    simpa using h
  have hd:p.natDegree≤9477 := by
    calc
      p.natDegree≤∑t:GoodTriple,(ipEval (Polynomial.X:K[X]) (detList t)).natDegree:=Polynomial.natDegree_prod_le _ _
      _≤∑_t:GoodTriple,13:=Finset.sum_le_sum (fun t _=>(ipEval_degree_le _).trans (npGenDet_length _ _ _))
      _=Fintype.card GoodTriple*13:=by simp
      _≤9477:=by omega
  obtain ⟨x,hx⟩ : ∃x:K,p.eval x≠0:=by
    by_contra! h
    have hr: (Finset.univ:Finset K).val ⊆ p.roots := by
      intro y _
      exact (Polynomial.mem_roots hp).mpr (h y)
    have hc:=Polynomial.card_le_degree_of_subset_roots hr
    rw [Finset.card_univ] at hc
    omega
  have hd':∀t:GoodTriple,ipEval x (detList t)≠0:=by
    intro t ht
    apply hx
    have he:p.eval x=∏t:GoodTriple,ipEval x (detList t):=by
      rw [Polynomial.eval_prod]
      apply Finset.prod_congr rfl
      intro t _
      have h:=ipEval_map (Polynomial.evalRingHom x) (Polynomial.X:K[X]) (detList t)
      simpa using h
    rw [he]
    exact Finset.prod_eq_zero (Finset.mem_univ t) ht
  refine ⟨x,?_⟩
  intro S
  apply block_rank_from_triples (npGeneric x) ?_ ?_ S
  · intro i j k hi hj hb
    exact npGenTriple_good x i j k hi hj hb (hd' ⟨(i,j,k),hi,hj,hb⟩)
  · exact npGenTriple_bad x

#print axioms generic_np_of_card
end
end PureMulti
