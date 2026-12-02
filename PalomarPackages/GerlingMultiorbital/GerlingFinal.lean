module
public import GerlingCompute
@[expose] public section
namespace Gerling
open Finset Polynomial
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

theorem coefficient_polynomials (a:ℕ)(ha:a<9):
    C (3:ℤ)*coeffPoly graphA a + coeffPoly graphQA a =
    C (3:ℤ)*coeffPoly graphB a + coeffPoly graphQB a := by
  let p:=C (3:ℤ)*coeffPoly graphA a + coeffPoly graphQA a
  let q:=C (3:ℤ)*coeffPoly graphB a + coeffPoly graphQB a
  change p=q
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq p q (f:=fun i : Fin 9 => ((i.val:ℤ)+8))
  · intro i j h
    apply Fin.ext
    change (i.val:ℤ)+8=(j.val:ℤ)+8 at h
    omega
  · intro i
    have h:=all_finite_checks ⟨i.val+8,by omega⟩ ⟨a,ha⟩
    have hi : 8 ≤ i.val + 8 := by omega
    unfold coeffEq at h
    change p.eval ((↑i.val:ℤ)+8)=q.eval ((↑i.val:ℤ)+8)
    have hcast:((↑i.val:ℤ)+8)=((i.val+8:ℕ):ℤ):=by simp
    rw [hcast]
    simp only [p,q,eval_add,eval_mul,eval_C]
    rw [coeffPoly_eval graphA _ a hi,coeffPoly_eval graphB _ a hi,
      coeffPoly_eval graphQA (i.val+8) a (by omega),coeffPoly_eval graphQB (i.val+8) a (by omega)]
    have hZ:=congrArg (fun t:ℕ => (t:ℤ)) h
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hZ
  · have hp:p.natDegree≤8:=
      (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (coeffPoly_degree graphA a))
        ((coeffPoly_degree graphQA a).trans (by decide)))
    have hq:q.natDegree≤8:=
      (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (coeffPoly_degree graphB a))
        ((coeffPoly_degree graphQB a).trans (by decide)))
    rw [Fintype.card_fin]
    exact lt_of_le_of_lt (max_le hp hq) (by decide)

theorem coeffEq_all (y a:ℕ)(ha:a<9):coeffEq y a := by
  by_cases hy:y<17
  · exact all_finite_checks ⟨y,hy⟩ ⟨a,ha⟩
  · have h:=congrArg (Polynomial.eval (y:ℤ)) (coefficient_polynomials a ha)
    simp only [eval_add,eval_mul,eval_C,coeffPoly_eval _ _ _ (show 8≤y by omega),
      coeffPoly_eval _ _ _ (show 7≤y by omega)] at h
    unfold coeffEq
    apply Int.ofNat_inj.mp
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using h

theorem graph_multi_eq (y z:ℕ):
    multiTwice graphA swap01 y z=multiTwice graphB swap01 y z := by
  unfold multiTwice
  rw [fixed_count_quotient graphA graphQA graphA_quotient,
      fixed_count_quotient graphB graphQB graphB_quotient]
  rw [colourCount_coeff_sum graphA graphA_sym graphA_clique y z 8 (by decide),
    colourCount_coeff_sum graphB graphB_sym graphB_clique y z 8 (by decide),
    colourCount_coeff_sum graphQA graphQA_sym graphQA_clique y z 8 (by decide),
    colourCount_coeff_sum graphQB graphQB_sym graphQB_clique y z 8 (by decide)]
  simp only [Finset.mul_sum,←Finset.sum_add_distrib,←mul_assoc,←add_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [show 3*coeffNatural graphA y a+coeffNatural graphQA y a =
      3*coeffNatural graphB y a+coeffNatural graphQB y a from coeffEq_all y a (mem_range.mp ha)]

theorem graph_orbital_ne : orbitalTwice graphA swap01 1 1≠orbitalTwice graphB swap01 1 1 := by
  unfold orbitalTwice
  rw [fixed_count_quotient graphA graphQA graphA_quotient,
      fixed_count_quotient graphB graphQB graphB_quotient]
  rw [colourCount_coeff_sum graphA graphA_sym graphA_clique 1 1 8 (by decide),
    colourCount_coeff_sum graphB graphB_sym graphB_clique 1 1 8 (by decide),
    colourCount_coeff_sum graphQA graphQA_sym graphQA_clique 1 1 8 (by decide),
    colourCount_coeff_sum graphQB graphQB_sym graphQB_clique 1 1 8 (by decide)]
  simp only [←Finset.sum_add_distrib,←add_mul]
  exact orbital_failure_count

/-- Full counterexample to Gerling's converse: same group C2, faithful action
on two simple graphs; equality for all admissible bivariate colour parameters,
but different ordinary orbital evaluations. -/
theorem gerling_converse_false :
    ∃ (G H:Graph 8)(τ:Equiv.Perm (Fin 8)),
      (∀ i,G i i=false) ∧ (∀i,H i i=false) ∧
      (∀i j,G i j=G j i) ∧ (∀i j,H i j=H j i) ∧
      Function.Involutive τ ∧ τ≠Equiv.refl (Fin 8) ∧
      (∀i j,G (τ i) (τ j)=G i j) ∧ (∀i j,H (τ i) (τ j)=H i j) ∧
      (∀y z,multiTwice G τ y z=multiTwice H τ y z) ∧
      orbitalTwice G τ 1 1≠orbitalTwice H τ 1 1 :=
  ⟨graphA,graphB,swap01,graphA_simple,graphB_simple,graphA_sym,graphB_sym,
    swap01_involutive,swap01_nontrivial,graphA_autom,graphB_autom,graph_multi_eq,graph_orbital_ne⟩

#print axioms gerling_converse_false
end
end Gerling
