module

public import FieldLine

@[expose] public section

namespace ThieryField
open ThieryHSOP
variable (K : Type*) [hK : Field K] [hC : CharZero K]
open scoped BigOperators

/-- Actual ring-theoretic failure, independent of the common-zero
characterization cited in Thiéry's paper. -/
theorem parameter_system_fails_all_sizes (k : ℕ) (hk : 0<k) :
    ¬ IsThieryParameterSystem K (12*k+1) := by
  obtain ⟨x,hne,hstar,hpowers,hm⟩ := common_zero_all_sizes (F:=AlgebraicClosure K) k hk
  let n := 12*k+1
  let m := 6*k*(12*k+1)
  have he : ∀ j:ℕ,0<j→j≤(n-1).choose 2→edgePower x j=0 := by
    intro j hj hjle
    exact hpowers j hj (by
      have hlt := proposed_degree_lt hk
      change (12*k).choose 2 < 6*(k*(12*k+1)) at hlt
      have hjle' : j≤(12*k).choose 2 := by simpa [n] using hjle
      simpa [m,mul_assoc] using lt_of_le_of_lt hjle' hlt)
  have hs : ∀ j:ℕ,0<j→j≤n→starPower x j=0 := by
    intro j hj _
    unfold starPower
    simp [hstar,zero_pow (Nat.ne_of_gt hj)]
  have hcard : Fintype.card (Edge (Fin n)) = m := by
    let f : Fin n ≃ Vert k := (ZMod.finEquiv _).toEquiv
    rw [Fintype.card_congr (edgeRelabel f),edge_card]
    simp [m,edgeCount,orbitCount,mul_assoc]
  have hM : 0<m := by
    unfold m
    positivity
  have hsum : edgePower x m=(m:AlgebraicClosure K) := by
    change ∀ e, x e^m=1 at hm
    unfold edgePower
    simp_rw [hm]
    rw [Finset.sum_const,Finset.card_univ,hcard,nsmul_eq_mul]
    simp
  have hdeg : 0<(evalLine (K:=K) x (edgePoly K n m)).natDegree := by
    rw [evalLine_edgePoly,hsum,Polynomial.natDegree_C_mul (by exact_mod_cast hM.ne'),
      Polynomial.natDegree_X_pow]
    exact hM
  have hnot := not_integral_of_nonconstant_line x he hs (edgePoly K n m) hdeg
  intro h
  apply hnot
  exact IsIntegral.of_mem_of_fg (invariantOverParameters K n) ((parameterSystem_iff_FG K n).mp h) (edgePoly K n m)
    (edgePoly_invariant K n m)

theorem thiery_original_conjecture_4_2_false :
    ¬ (∀ n:ℕ,3≤n→IsThieryParameterSystem K n) := by
  intro h
  exact parameter_system_fails_all_sizes K 1 (by decide) (h 13 (by decide))

#print axioms common_zero_all_sizes
#print axioms parameter_system_fails_all_sizes
#print axioms thiery_original_conjecture_4_2_false

end ThieryField
