module
public import PowerSumInteriorPolyDerivative
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
namespace Erdos1983PowerSum
open Polynomial Finset
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 500000

lemma reflect_rootFactors {ι:Type*}(z:ι→ℂ)(S:Finset ι):
    (∏i∈S,(X-C (z i))).reflect S.card=∏i∈S,(1-C (z i)*X):=by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.card_insert_of_notMem ha,Finset.prod_insert ha,Finset.prod_insert ha,
      Nat.add_comm S.card 1]
    have h1:(X-C (z a):ℂ[X]).natDegree≤1:=by
      exact (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    have hS:(∏i∈S,(X-C (z i):ℂ[X])).natDegree≤S.card:=by
      apply (natDegree_prod_le _ _).trans
      calc
        _≤∑i∈S,(1:ℕ):=by
          apply sum_le_sum
          intro i _
          exact (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
        _=S.card:=by simp
    rw [Polynomial.reflect_mul _ _ h1 hS,ih,Polynomial.reflect_sub,
      Polynomial.reflect_one_X,Polynomial.reflect_C,pow_one]

/-- Reflection at degree n handles possible zero roots, so the exact root
tuple has n entries even when the reciprocal polynomial has lower degree. -/
lemma recipPolynomial_repr_of_degree {n:ℕ}{P:ℂ[X]}
    (hd:P.natDegree≤n)(h0:P.coeff 0=1):
    ∃ z:Fin n→ℂ,recipPolynomial z=P:=by
  let Q:=P.reflect n
  have hc:Q.coeff n=1:=by
    dsimp [Q]
    rw [Polynomial.coeff_reflect,Polynomial.revAt_le le_rfl,Nat.sub_self,h0]
  have hQ:Q.natDegree=n:=by
    apply le_antisymm
    · exact Polynomial.natDegree_reflect_le.trans (max_le le_rfl hd)
    · apply le_natDegree_of_ne_zero
      rw [hc]
      exact one_ne_zero
  have hm:Q.Monic:=by
    unfold Polynomial.Monic Polynomial.leadingCoeff
    rw [hQ,hc]
  have hs:Q.Splits:=IsAlgClosed.splits Q
  let L:=Q.roots.toList
  have hL:L.length=n:=by
    dsimp [L]
    rw [Multiset.length_toList,←hs.natDegree_eq_card_roots,hQ]
  let z:Fin n→ℂ:=fun i=>L.get (Fin.cast hL.symm i)
  have hOf:List.ofFn z=L:=by
    rw [←List.ofFn_get L,List.ofFn_congr hL]
  have hf:∏i,(X-C (z i))=Q:=by
    rw [←Fin.prod_ofFn]
    change (List.ofFn ((fun w:ℂ=>X-C w)∘z)).prod=Q
    rw [←List.map_ofFn,hOf]
    dsimp [L]
    rw [Multiset.prod_map_toList,←hs.eq_prod_roots_of_monic hm]
  have hRef:=congrArg (fun p:ℂ[X]=>p.reflect n) hf
  have hZ:=reflect_rootFactors z Finset.univ
  simp only [Finset.card_univ,Fintype.card_fin] at hZ
  refine ⟨z,?_⟩
  unfold recipPolynomial
  rw [←hZ,hRef]
  simp [Q]

lemma recipPolynomial_derivative_zero_of_two {n:ℕ}(z:Fin n→ℂ)
    {i j:Fin n}(hij:i≠j)(hi:z i=1)(hj:z j=1):
    (recipPolynomial z).derivative.eval 1=0:=by
  unfold recipPolynomial
  rw [Polynomial.derivative_prod_finset,Polynomial.eval_finsetSum]
  apply Finset.sum_eq_zero
  intro a _
  rw [Polynomial.eval_mul,Polynomial.eval_prod]
  have hz:(∏b∈Finset.univ.erase a,(1-C (z b)*X:ℂ[X]).eval 1)=0:=by
    by_cases ha:a=i
    · apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨by simpa [ha] using hij.symm,mem_univ j⟩)
      simp [hj]
    · apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm ha,mem_univ i⟩)
      simp [hi]
  rw [hz,zero_mul]

/-- The finite Pascal correction realizes exactly one unit-modulus entry
equal to 1 and all other entries strictly inside the unit disk. -/
theorem interior_construct {n m:ℕ}{q:ℝ}(hm:Even m)(hmn:m<n)
    (hq0:0<q)(hq1:q<1):
    0<ratioAtOne n m q ∧
      ∃ z:Fin n→ℂ,Inside z ∧ recipPolynomial z=correctedPoly n m q:=by
  refine ⟨ratioAtOne_pos hm hmn.le hq0 hq1,?_⟩
  obtain ⟨z,hz⟩:=recipPolynomial_repr_of_degree
    (correctedPoly_degree hmn.le q) (correctedPoly_coeff_zero hmn q)
  refine ⟨z,?_,hz⟩
  have h1:(recipPolynomial z).eval 1=0:=by
    rw [hz]
    exact correctedPoly_eval_one hm hmn hq0 hq1
  rw [recipPolynomial_eval] at h1
  obtain ⟨i,_,hi⟩:=Finset.prod_eq_zero_iff.mp h1
  have hi':z i=1:=by
    simpa only [mul_one] using (sub_eq_zero.mp hi).symm
  refine ⟨i,hi',?_⟩
  intro j hji
  by_contra! hj
  have hj0:z j≠0:=by
    intro he
    rw [he,norm_zero] at hj
    norm_num at hj
  have hinv:‖(z j)⁻¹‖≤1:=by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hj
  have he: (correctedPoly n m q).eval ((z j)⁻¹)=0:=by
    rw [←hz]
    exact recipPolynomial_eval_of_ne_zero z j hj0
  have he':(z j)⁻¹=1:=by
    by_contra hne
    exact correctedPoly_eval_ne_zero hm hmn hq0 hq1 hinv hne he
  have hj':z j=1:=by simpa using congrArg Inv.inv he'
  have hdz:=recipPolynomial_derivative_zero_of_two z hji.symm hi' hj'
  rw [hz] at hdz
  exact correctedPoly_derivative_one_ne_zero hm hmn hq0 hq1 hdz

#print axioms interior_construct
end
end Erdos1983PowerSum
