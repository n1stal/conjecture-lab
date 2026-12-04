module
public import LagrangeWeights

@[expose] public section
namespace C19
noncomputable section
open Finset Polynomial
open scoped BigOperators Polynomial
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option maxHeartbeats 500000
variable {J F : Type} [DecidableEq J] [Field F]

theorem clearedResidue_degree (s : Finset J) (v : J → F) (hs : s.Nonempty) :
    (clearedResidue s v).degree < (s.card : WithBot ℕ) := by
  have hnat : (clearedResidue s v).natDegree ≤ s.card-1 := by
    unfold clearedResidue
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ s.erase i, 1 := by
        apply Finset.sum_le_sum
        intro j hj
        exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
          (Polynomial.natDegree_C_mul_le _ _ |>.trans (by simp)))
      _ = s.card-1 := by simp [Finset.card_erase_of_mem hi]
  exact Polynomial.degree_le_natDegree.trans_lt
    (by exact_mod_cast (show (clearedResidue s v).natDegree < s.card by
      have := Finset.Nonempty.card_pos hs; omega))

theorem clearedResidue_one (s : Finset J) (v : J → F) (hs : s.Nonempty)
    (hv : Set.InjOn v s) (hn : ∀ i∈s, v i ≠ 0) :
    clearedResidue s v = 1 := by
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq s
    (v := fun i => -(v i)⁻¹)
  · intro i hi j hj he
    apply hv hi hj
    simpa using he
  · exact clearedResidue_degree s v hs
  · rw [Polynomial.degree_one]
    exact_mod_cast hs.card_pos
  · intro i hi
    rw [clearedResidue_at_node s v hv hn i hi, Polynomial.eval_one]

theorem residue_partial_fractions (s : Finset J) (v : J → F) (hs : s.Nonempty)
    (hv : Set.InjOn v s) (hn : ∀ i∈s, v i ≠ 0)
    (z : F) (hz : ∀ i∈s, 1+v i*z ≠ 0) :
    (∏ i ∈ s, (1+v i*z))⁻¹ =
      ∑ i ∈ s, residue s v i / (1+v i*z) := by
  have he := congrArg (Polynomial.eval z) (clearedResidue_one s v hs hv hn)
  simp only [clearedResidue,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_prod,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_X] at he
  have hp : (∏ i ∈ s, (1+v i*z)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hz
  calc
    _ = 1 * (∏ i ∈ s, (1+v i*z))⁻¹ := by simp
    _ = (∑ i ∈ s, residue s v i * ∏ j ∈ s.erase i, (1+v j*z)) *
        (∏ i ∈ s, (1+v i*z))⁻¹ := by rw [he]
    _ = _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.prod_erase_mul s (fun j => 1+v j*z) hi]
      have hpe : (∏ j ∈ s.erase i, (1+v j*z))≠0 :=
        Finset.prod_ne_zero_iff.mpr (fun j hj => hz j (Finset.mem_of_mem_erase hj))
      have cancel (c a b : F) (ha : a≠0) (hb : b≠0) :
          (c*a)*(a*b)⁻¹=c/b := by field_simp
      exact cancel _ _ _ hpe (hz i hi)

theorem residue_scale (s : Finset J) (v : J → F) (i : J) (hi : i∈s)
    (t : F) (ht : t≠0) (hv : Set.InjOn v s) :
    residue s (fun j => v j / t) i = residue s v i := by
  unfold residue
  simp_rw [← sub_div]
  rw [div_pow,Finset.prod_div_distrib,Finset.prod_const,Finset.card_erase_of_mem hi]
  have hd : (∏ j ∈ s.erase i, (v i-v j))≠0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr (fun he => (Finset.mem_erase.mp hj).1
      ((hv hi (Finset.mem_erase.mp hj).2 he).symm))
  field_simp [ht,hd]

theorem residue_erase (s : Finset J) (v : J → F) (i j : J)
    (hi : i∈s) (hj : j∈s) (hij : i≠j) (hvi : v i≠0)
    (hv : Set.InjOn v s) :
    residue (s.erase j) v i = residue s v i * (1-v j/v i) := by
  have hmem : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hij.symm,hj⟩
  have hp := Finset.prod_erase_mul (s.erase i) (fun k => v i-v k) hmem
  have herase : (s.erase i).erase j=(s.erase j).erase i := by
    ext k; simp only [Finset.mem_erase]; tauto
  rw [herase] at hp
  unfold residue
  rw [Finset.card_erase_of_mem hj,← hp]
  have hd : (∏ k ∈ (s.erase j).erase i, (v i-v k))≠0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro k hk
    exact sub_ne_zero.mpr (fun he => (Finset.mem_erase.mp hk).1
      ((hv hi (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)) he).symm))
  have hd2 : v i-v j≠0 := sub_ne_zero.mpr (fun h => hij (hv hi hj h))
  have hc : 2≤s.card := by
    have hsub : ({i,j}:Finset J)⊆s := by
      intro k hk
      simp only [Finset.mem_insert,Finset.mem_singleton] at hk
      rcases hk with rfl|rfl <;> assumption
    have := Finset.card_le_card hsub
    simpa [hij] using this
  have hn : s.card-1=(s.card-1-1)+1 := by omega
  rw [hn,pow_succ]
  field_simp [hvi,hd,hd2]
  congr 1

#print axioms residue_partial_fractions
#print axioms residue_scale
#print axioms residue_erase
end
end C19
