module
public import Model
@[expose] public section
namespace HypergraphActivities
open Finset SimpleGraph
variable {n m : ℕ}

def grow (G : Graph n m) (S : Finset (Node n m)) : Finset (Node n m) :=
  S ∪ univ.filter (fun v => ∃ u ∈ S, adj G u v)

def reach (G : Graph n m) (o : Node n m) : ℕ → Finset (Node n m)
  | 0 => {o}
  | k+1 => grow G (reach G o k)

theorem mem_reach_step {G : Graph n m} {o v : Node n m} {k : ℕ} (h : v ∈ reach G o k) :
    v ∈ reach G o (k+1) := by
  simp only [reach, grow, mem_union]; exact Or.inl h

theorem mem_reach_mono {G : Graph n m} {o v : Node n m} {k l : ℕ} (hkl : k ≤ l)
    (h : v ∈ reach G o k) : v ∈ reach G o l := by
  induction l, hkl using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact mem_reach_step ih

theorem reach_sound (G : Graph n m) (o : Node n m) (k : ℕ) :
    ∀ v ∈ reach G o k, (incGraph G).Reachable o v := by
  induction k with
  | zero => intro v hv; simp [reach] at hv; subst v; exact SimpleGraph.Reachable.refl _
  | succ k ih =>
    intro v hv
    simp only [reach, grow, mem_union, mem_filter, mem_univ, true_and] at hv
    rcases hv with hv | ⟨u,hu,h⟩
    · exact ih v hv
    · exact (ih u hu).trans (SimpleGraph.Adj.reachable h)

theorem reach_walk (G : Graph n m) {o v : Node n m} (p : (incGraph G).Walk o v) :
    v ∈ reach G o p.length := by
  induction p using SimpleGraph.Walk.concatRec with
  | Hnil => simp [reach]
  | Hconcat p h ih =>
    simp only [SimpleGraph.Walk.length_concat, reach, grow, mem_union, mem_filter, mem_univ, true_and]
    exact Or.inr ⟨_,ih,h⟩

theorem reach_connected_iff (G : Graph n m) (o : Node n m) :
    reach G o (n+m) = univ ↔ (incGraph G).Connected := by
  constructor
  · intro h
    let : Nonempty (Node n m) := ⟨o⟩
    refine ⟨fun x y => ?_⟩
    exact (reach_sound G o (n+m) x (by rw [h]; exact mem_univ _)).symm.trans
        (reach_sound G o (n+m) y (by rw [h]; exact mem_univ _))
  · intro h
    ext v
    simp only [mem_univ, iff_true]
    obtain ⟨p,hp⟩ := (h o v).exists_isPath
    apply mem_reach_mono (k:=p.length) _ (reach_walk G p)
    have hl := hp.length_lt_natCard
    simpa [Nat.card_eq_fintype_card, Fintype.card_sum] using (Nat.le_of_lt hl)

theorem edgeVerts_injective (n m : ℕ) : Function.Injective (@edgeVerts n m) := by
  intro a b h
  rw [edgeVerts, edgeVerts, Sym2.eq_iff] at h
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Prod.ext (Sum.inl.inj h₁) (Sum.inr.inj h₂)
  · cases h₁

theorem edgeSet_eq_image (G : Graph n m) : (incGraph G).edgeSet = edgeVerts '' (G : Set (Edge n m)) := by
  ext e
  induction e using Sym2.ind with
  | h u v =>
    rw [SimpleGraph.mem_edgeSet]
    cases u <;> cases v <;> simp [incGraph, adj, edgeVerts]

theorem edgeSet_card (G : Graph n m) : Nat.card (incGraph G).edgeSet = G.card := by
  rw [Nat.card_coe_set_eq, edgeSet_eq_image, Set.ncard_image_of_injective _ (edgeVerts_injective n m)]
  exact Set.ncard_coe_finset _

def treeB (G : Graph n m) (o : Node n m) : Bool :=
  decide (G.card + 1 = n+m ∧ reach G o (n+m) = univ)

theorem treeB_iff (G : Graph n m) (o : Node n m) : treeB G o = true ↔ (incGraph G).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card, edgeSet_card]
  simp only [treeB, decide_eq_true_eq, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, reach_connected_iff]
  exact and_comm

end HypergraphActivities
