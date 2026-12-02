module

public import KConnectPaths
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

set_option autoImplicit false
namespace VerkamaOptimal
open SimpleGraph
open D5.S3.Combinatorics.Graph.Walks.MengerCertificates
noncomputable section
open scoped BigOperators

theorem path_degree_sum {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Fin k → Finset (Fin n)) (hdisj : ∀ i j, i≠j → Disjoint (S i) (S j)) (v : Fin n) :
    (nbr G (Finset.univ.biUnion S) v).card = ∑ i, (nbr G (S i) v).card := by
  classical
  have he : nbr G (Finset.univ.biUnion S) v = Finset.univ.biUnion (fun i => nbr G (S i) v) := by
    ext x
    simp only [mem_nbr,Finset.mem_biUnion,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨⟨i,hi⟩,ha⟩
      exact ⟨i,hi,ha⟩
    · rintro ⟨i,hi,ha⟩
      exact ⟨⟨i,hi⟩,ha⟩
  rw [he]
  apply Finset.card_biUnion
  intro i _ j _ hij
  exact (hdisj i j hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

theorem path_degree_basic {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Fin k → Finset (Fin n)) (hdisj : ∀ i j, i≠j → Disjoint (S i) (S j)) (v : Fin n)
    (hl : ∀ i, 1≤(nbr G (S i) v).card) :
    k≤(nbr G (Finset.univ.biUnion S) v).card := by
  rw [path_degree_sum G S hdisj v]
  calc
    k = ∑ _i : Fin k, (1:ℕ) := by simp
    _ ≤ _ := Finset.sum_le_sum (fun i _ => hl i)

theorem path_degree_internal {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Fin k → Finset (Fin n)) (hdisj : ∀ i j, i≠j → Disjoint (S i) (S j)) (v : Fin n)
    (hl : ∀ i, 1≤(nbr G (S i) v).card) (i : Fin k) (hi : 2≤(nbr G (S i) v).card) :
    k+1≤(nbr G (Finset.univ.biUnion S) v).card := by
  rw [path_degree_sum G S hdisj v]
  calc
    k+1 = ∑ j : Fin k, (1 + if j=i then 1 else 0 : ℕ) := by simp [Finset.sum_add_distrib]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      by_cases h : j=i
      · subst j; simpa using hi
      · simpa [h] using hl j

end
end VerkamaOptimal
