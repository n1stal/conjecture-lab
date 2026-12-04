module
public import A38Proof.Derivative

@[expose] public section
open Polynomial
open scoped BigOperators
namespace A38
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section

theorem even_cheb_degree (j:ℕ) :
    (Polynomial.Chebyshev.T ℝ (2*(j:ℤ))).natDegree=2*j := by
  rw [Polynomial.Chebyshev.natDegree_T,Int.natAbs_mul]
  simp

theorem targetPoly_even (m:ℕ) (c:Phase m) (x:ℝ) :
    (targetPoly m c).eval (-x)=(targetPoly m c).eval x := by
  simp only [targetPoly,eval_finset_sum,eval_real_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.Chebyshev.T_eval_neg,Int.negOnePow_even]
  · simp
  · exact even_two.mul_right _

theorem targetPoly_degree (m:ℕ) (c:Phase m) (ht:c (Fin.last m)≠0) :
    (targetPoly m c).natDegree=2*m := by
  apply le_antisymm
  · apply Polynomial.natDegree_le_of_degree_le
    apply (Polynomial.degree_sum_le _ _).trans
    apply Finset.sup_le
    intro j _
    apply (Polynomial.degree_smul_le _ _).trans
    apply Polynomial.degree_le_of_natDegree_le
    rw [even_cheb_degree]
    omega
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [←Polynomial.lcoeff_apply]
    unfold targetPoly
    rw [map_sum,Finset.sum_eq_single (Fin.last m)]
    · rw [map_smul,Polynomial.lcoeff_apply,smul_eq_mul]
      have hd: (Polynomial.Chebyshev.T ℝ (2*((Fin.last m).val:ℤ))).natDegree=2*m := by
        rw [even_cheb_degree,Fin.val_last]
      rw [←hd,Polynomial.coeff_natDegree]
      exact mul_ne_zero ht (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.Chebyshev.T_ne_zero _ _))
    · intro j _ hj
      rw [map_smul,Polynomial.lcoeff_apply,Polynomial.coeff_eq_zero_of_natDegree_lt,smul_zero]
      rw [even_cheb_degree]
      have hj' : j.val<m := by
        have hle:=Nat.le_of_lt_succ j.isLt
        have hn:j.val≠m:=fun h=>hj (Fin.ext h)
        omega
      omega
    · intro hj
      exact False.elim (hj (Finset.mem_univ _))

theorem poly_sup_of_synth (m:ℕ) (c:Phase m) (B:ℝ)
    (h:∀ θ, |synth m c θ|<B) :
    ∀ x∈Set.Icc (-1:ℝ) 1, |(targetPoly m c).eval x|<B := by
  intro x hx
  rw [←Real.cos_arccos hx.1 hx.2,targetPoly_eval_cos]
  exact h (Real.arccos x)

#print axioms targetPoly_degree
#print axioms targetPoly_even
end
end A38
