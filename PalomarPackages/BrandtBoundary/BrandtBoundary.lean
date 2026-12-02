module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Lean.Elab.Tactic.Omega

@[expose] public section

namespace BrandtBoundary
open SimpleGraph

/-- The six cycle vertices are 0,...,5, and 6,7,8 join opposite pairs.
The additional edges are 6–7 and 6–8. -/
def edge (u v : Fin 9) : Prop :=
  (u.val < 6 ∧ v.val < 6 ∧ ((u.val+1)%6 = v.val ∨ (v.val+1)%6 = u.val)) ∨
  (6 ≤ u.val ∧ v.val < 6 ∧ v.val % 3 = u.val - 6) ∨
  (6 ≤ v.val ∧ u.val < 6 ∧ u.val % 3 = v.val - 6) ∨
  (u.val = 6 ∧ (v.val = 7 ∨ v.val = 8)) ∨
  (v.val = 6 ∧ (u.val = 7 ∨ u.val = 8))
instance : DecidableRel edge := fun u v => by unfold edge; infer_instance

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def witness : SimpleGraph (Fin 9) where
  Adj := edge
  symm := ⟨by intro u v; revert u v; decide⟩
  loopless := ⟨by intro u; revert u; decide⟩

instance : DecidableRel witness.Adj := fun _ _ => inferInstanceAs (Decidable (edge _ _))

theorem no_triangle : ∀ u v w : Fin 9,
    ¬ (witness.Adj u v ∧ witness.Adj u w ∧ witness.Adj v w) := by decide

theorem cliqueFree : witness.CliqueFree 3 := by
  intro t ht
  obtain ⟨u,v,w,huv,huw,hvw,_⟩ := (SimpleGraph.is3Clique_iff.mp ht)
  exact no_triangle u v w ⟨huv,huw,hvw⟩

theorem nonedge_has_common_neighbor :
    ∀ u v : Fin 9, u ≠ v → ¬witness.Adj u v →
      ∃ w : Fin 9, witness.Adj u w ∧ witness.Adj v w := by decide

theorem maximal_triangleFree : Maximal (fun H : SimpleGraph (Fin 9) => H.CliqueFree 3) witness := by
  refine ⟨cliqueFree, ?_⟩
  intro H hH hle u v huv
  by_contra hno
  obtain ⟨w,huw,hvw⟩ := nonedge_has_common_neighbor u v (H.ne_of_adj huv) hno
  exact hH {u,v,w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨huv,hle huw,hle hvw⟩)

theorem min_degree : ∀ v : Fin 9, 3 ≤ witness.degree v := by
  simp_rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
  decide

theorem high_degree : witness.degree (6 : Fin 9) = 4 := by
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
  decide

theorem twinFree : ∀ u v : Fin 9, (∀ w : Fin 9, witness.Adj u w ↔ witness.Adj v w) → u = v := by decide

/-- A blow-up is a graph obtained by replacing each base vertex with a
nonempty independent set, with complete joins for every base edge. -/
def IsBlowup {α : Type*} (G : SimpleGraph α) {β : Type*} (H : SimpleGraph β) : Prop :=
  ∃ f : α → β, Function.Surjective f ∧ ∀ u v, G.Adj u v ↔ H.Adj (f u) (f v)

theorem blowup_base_card {β : Type*} [Fintype β] {H : SimpleGraph β}
    (h : IsBlowup witness H) : Fintype.card β = 9 := by
  obtain ⟨f,hs,hAdj⟩ := h
  have hi : Function.Injective f := by
    intro u v huv
    apply twinFree u v
    intro w
    rw [hAdj, hAdj, huv]
  let e := Equiv.ofBijective f ⟨hi,hs⟩
  have hc := Fintype.card_congr e
  simpa using hc.symm

/-- An Andrásfai graph Γ_k has exactly 3k−1 vertices. The conclusion
excludes even arbitrary graphs of that order, stronger than necessary. -/
theorem not_andrasfai_blowup (k : ℕ) (_hk : 1 ≤ k)
    (H : SimpleGraph (Fin (3*k-1))) : ¬ IsBlowup witness H := by
  intro h
  have hc := blowup_base_card h
  rw [Fintype.card_fin] at hc
  omega

/-- A Vega graph Υᵐⁿ_i has 3i+7−m−n vertices with i≥2, m,n≤1. -/
theorem not_vega_blowup (i m n : ℕ) (hi : 2 ≤ i) (hm : m ≤ 1) (hn : n ≤ 1)
    (H : SimpleGraph (Fin (3*i+7-m-n))) : ¬ IsBlowup witness H := by
  intro h
  have hc := blowup_base_card h
  rw [Fintype.card_fin] at hc
  omega

/-- The six-cycle witnesses failure of the original property D₂:
each vertex sees exactly two positions. -/
theorem two_cycle_neighbors : ∀ u : Fin 9,
    (Finset.univ.filter (fun w : Fin 6 => witness.Adj u ⟨w.val, by omega⟩)).card = 2 := by decide

/-- Counterexample with all source inequalities (multiplied by 3),
maximal triangle-freeness, and no blow-up of any possible template order. -/
theorem boundary_witness :
    ∃ G : SimpleGraph (Fin 9), ∃ _inst : DecidableRel G.Adj,
      Maximal (fun H : SimpleGraph (Fin 9) => H.CliqueFree 3) G ∧
      (∀ v, 9 ≤ 3 * G.degree v) ∧
      (∃ v, 9 < 3 * G.degree v) ∧
      (∀ k, 1 ≤ k → ∀ H : SimpleGraph (Fin (3*k-1)), ¬ IsBlowup G H) ∧
      (∀ i m n, 2 ≤ i → m ≤ 1 → n ≤ 1 →
        ∀ H : SimpleGraph (Fin (3*i+7-m-n)), ¬ IsBlowup G H) := by
  refine ⟨witness, inferInstance, maximal_triangleFree, ?_, ?_,
    not_andrasfai_blowup, not_vega_blowup⟩
  · intro v
    have h := min_degree v
    omega
  · exact ⟨6, by rw [high_degree]; decide⟩

#print axioms boundary_witness
#print axioms two_cycle_neighbors
end BrandtBoundary
