module
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace ErdosHobbsPayan1982
open Finset
open scoped Classical

variable {α : Type*}

/-- Reflexive adjacency, i.e. closed neighbourhood in an actual simple graph. -/
def ClosedAdj (G : SimpleGraph α) (u v : α) : Prop := u=v ∨ G.Adj u v

lemma closed_refl (G : SimpleGraph α) (v:α) : ClosedAdj G v v := Or.inl rfl

lemma closed_symm {G : SimpleGraph α} {u v:α} (h:ClosedAdj G u v) : ClosedAdj G v u := by
  rcases h with he|he
  · exact Or.inl he.symm
  · exact Or.inr he.symm

noncomputable def closedNbr [Fintype α] [DecidableEq α] (G : SimpleGraph α) (u:α) : Finset α :=
  univ.filter (ClosedAdj G u)

lemma mem_closedNbr [Fintype α] [DecidableEq α] (G:SimpleGraph α) {u v:α} :
    v∈closedNbr G u ↔ ClosedAdj G u v := by
  classical
  simp [closedNbr]

/-- Finite clique, equivalent to ordinary adjacency on distinct points. -/
def Clique (G:SimpleGraph α) (S:Finset α) : Prop :=
  ∀u∈S,∀v∈S,ClosedAdj G u v

/-- Inclusion-maximal clique, NOT maximum-cardinality clique. -/
def MaxClique (G:SimpleGraph α) (S:Finset α) : Prop :=
  Clique G S ∧ ∀v, (∀u∈S,ClosedAdj G v u) → v∈S

def IntersectingMaxCliques [DecidableEq α] (G:SimpleGraph α) : Prop :=
  ∀S T:Finset α,MaxClique G S→MaxClique G T→(S∩T).Nonempty

lemma clique_insert {G:SimpleGraph α} [DecidableEq α] {S:Finset α} {v:α}
    (h:Clique G S) (hv:∀u∈S,ClosedAdj G v u) : Clique G (insert v S) := by
  intro a ha b hb
  rcases mem_insert.mp ha with he|haS
  · subst a
    rcases mem_insert.mp hb with he|hbS
    · subst b
      exact closed_refl _ _
    · exact hv _ hbS
  · rcases mem_insert.mp hb with he|hbS
    · subst b
      exact closed_symm (hv _ haS)
    · exact h _ haS _ hbS

lemma clique_singleton [DecidableEq α] (G:SimpleGraph α)(v:α) : Clique G {v} := by
  intro a ha b hb
  rw [mem_singleton.mp ha,mem_singleton.mp hb]
  exact closed_refl _ _

lemma exists_maxClique [Fintype α] [DecidableEq α] (G:SimpleGraph α)
    {S:Finset α} (h:Clique G S) : ∃T:Finset α,MaxClique G T ∧ S⊆T := by
  classical
  let fs := (univ.powerset : Finset (Finset α)).filter (fun T=>Clique G T ∧ S⊆T)
  have hs : S∈fs := by simp [fs,h]
  obtain ⟨T,hT,hm⟩ := exists_max_image fs Finset.card ⟨S,hs⟩
  have hTP : Clique G T ∧ S⊆T := (mem_filter.mp hT).2
  refine ⟨T,⟨hTP.1,?_⟩,hTP.2⟩
  intro x hx
  by_contra hnot
  have hi : insert x T∈fs := by
    apply mem_filter.mpr
    exact ⟨mem_powerset.mpr (subset_univ _),clique_insert hTP.1 hx,
      hTP.2.trans (subset_insert _ _)⟩
  have hc := hm _ hi
  rw [card_insert_of_notMem hnot] at hc
  omega

lemma maxClique_nonempty [Nonempty α] {G:SimpleGraph α} {C:Finset α}
    (h:MaxClique G C) : C.Nonempty := by
  classical
  by_contra hn
  have he : C=∅ := Finset.not_nonempty_iff_eq_empty.mp hn
  obtain ⟨v⟩ := (inferInstance : Nonempty α)
  have hv : v∈C := h.2 v (by simp [he])
  simp [he] at hv

lemma clique_closed_mem [Fintype α] [DecidableEq α] {G:SimpleGraph α} {C:Finset α}
    (h:Clique G C) {x y:α} (hx:x∈C)(hy:y∈C) : y∈closedNbr G x :=
  (mem_closedNbr G).mpr (h _ hx _ hy)

lemma maxClique_eq_closedNbr [Fintype α] [DecidableEq α] {G:SimpleGraph α} {C:Finset α}
    (h:MaxClique G C) {v:α} (hv:v∈C) (hc:Clique G (closedNbr G v)) :
    C=closedNbr G v := by
  apply Subset.antisymm
  · intro u hu
    exact clique_closed_mem h.1 hv hu
  · intro u hu
    apply h.2
    intro x hx
    exact hc _ hu _ (clique_closed_mem h.1 hv hx)

/-- Literal finite independent-set relation and maximality in the complement. -/
def MaxIndependent (G:SimpleGraph α) (S:Finset α) : Prop :=
  (∀u∈S,∀v∈S,u=v ∨ ¬G.Adj u v) ∧
  ∀v,(∀u∈S,v=u ∨ ¬G.Adj v u)→v∈S

lemma maxClique_compl_iff {G:SimpleGraph α} {S:Finset α} :
    MaxClique Gᶜ S ↔ MaxIndependent G S := by
  classical
  have he : ∀u v:α, ClosedAdj Gᶜ u v ↔ (u=v ∨ ¬G.Adj u v) := by
    intro u v
    by_cases h : u=v
    · simp [ClosedAdj,h]
    · simp [ClosedAdj,SimpleGraph.compl_adj,h]
  simp only [MaxClique,Clique,MaxIndependent,he]

end ErdosHobbsPayan1982
