module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace CazenaveRank
open Finset Matrix Polynomial
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A symmetric matrix has a nonzero principal minor of its full rank. -/
theorem principal_rank (A : Matrix V V ℝ) (hA : A.IsHermitian) :
    ∃ S : Finset V, S.card = A.rank ∧
      (A.submatrix (Subtype.val : S → V) (Subtype.val : S → V)).det ≠ 0 := by
  classical
  let z : Finset V := univ.filter (fun i => hA.eigenvalues i = 0)
  let nz : Finset V := univ.filter (fun i => hA.eigenvalues i ≠ 0)
  let f : V → ℝ[X] := fun i => X - C (hA.eigenvalues i)
  have hnz : nz.card = A.rank := by
    rw [hA.rank_eq_card_non_zero_eigs]
    symm
    rw [Fintype.card_subtype]
  have hz : z.card = Fintype.card V - A.rank := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset V))
      (fun i => hA.eigenvalues i = 0)
    change z.card+nz.card = _ at h
    rw [hnz, card_univ] at h
    omega
  have hpz : (∏ i ∈ z, f i)= X ^ z.card := by
    apply prod_eq_pow_card
    intro i hi
    have hzero : hA.eigenvalues i = 0 := (mem_filter.mp hi).2
    simp [f,hzero]
  have hp : A.charpoly = X ^ z.card * ∏ i ∈ nz, f i := by
    rw [hA.charpoly_eq]
    change (∏ i, f i) = _
    rw [← prod_filter_mul_prod_filter_not (univ : Finset V) (fun i => hA.eigenvalues i = 0) f]
    change (∏ i ∈ z, f i) * (∏ i ∈ nz, f i) = _
    rw [hpz]
  have hcoeff : A.charpoly.coeff (Fintype.card V-A.rank) ≠ 0 := by
    rw [hp,← hz]
    have hcoef := coeff_X_pow_mul (∏ i ∈ nz, f i) z.card 0
    simp only [Nat.zero_add] at hcoef
    rw [hcoef,coeff_zero_eq_eval_zero,eval_prod]
    apply prod_ne_zero_iff.mpr
    intro i hi
    have hn : hA.eigenvalues i ≠ 0 := (mem_filter.mp hi).2
    simp [f,hn]
  rw [Matrix.charpoly_coeff_eq_sum_minors A A.rank A.rank_le_card_height] at hcoeff
  by_contra! h
  have hsum : (∑ s ∈ (univ : Finset V).powersetCard A.rank,
      (A.submatrix (Subtype.val : s → V) (Subtype.val : s → V)).det) = 0 := by
    apply sum_eq_zero
    intro s hs
    exact h s (mem_powersetCard.mp hs).2
  rw [hsum,mul_zero] at hcoeff
  exact hcoeff rfl

/-- A nonzero principal determinant supplies an adjacent permutation cover. -/
theorem rank_cover_matrix (A : Matrix V V ℝ) (hA : A.IsHermitian) :
    ∃ S : Finset V, S.card = A.rank ∧ ∃ σ : Equiv.Perm S,
      ∀ i : S, A (σ i).val i.val ≠ 0 := by
  classical
  obtain ⟨s,hs,hd⟩ := principal_rank A hA
  refine ⟨s,hs,?_⟩
  by_contra! h
  apply hd
  rw [Matrix.det_apply]
  apply sum_eq_zero
  intro σ _
  obtain ⟨i,hi⟩ := h σ
  have hprod : (∏ j : s, (A.submatrix (Subtype.val : s → V) (Subtype.val : s → V)) (σ j) j) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact hi
  rw [hprod,smul_zero]

end CazenaveRank
#print axioms CazenaveRank.principal_rank
#print axioms CazenaveRank.rank_cover_matrix

