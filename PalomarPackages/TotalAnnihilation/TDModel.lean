module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace TotalAnnihilation
open Finset
set_option linter.unusedSectionVars false
variable {V : Type*} [LinearOrder V]

def Adj (E : Finset (V×V)) (u v : V) : Prop := (u,v) ∈ E ∨ (v,u) ∈ E

instance (E : Finset (V×V)) (u v : V) : Decidable (Adj E u v) := inferInstanceAs (Decidable (_∨_))

def GraphValid (S : Finset V) (E : Finset (V×V)) : Prop :=
  ∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 < e.2

def nbr (S : Finset V) (E : Finset (V×V)) (u : V) : Finset V := S.filter (Adj E u)

def deg (S : Finset V) (E : Finset (V×V)) (u : V) : ℕ := (nbr S E u).card

def Good (S : Finset V) (E : Finset (V×V)) : Prop :=
  GraphValid S E ∧ (∀ v ∈ S, 1 ≤ deg S E v) ∧
  (∀ u v, Adj E u v → 3 ≤ deg S E u + deg S E v)

def TD (S : Finset V) (E : Finset (V×V)) (D : Finset V) : Prop :=
  D ⊆ S ∧ (∀ v∈S, ∃ u∈D, Adj E v u)

def Annihilates (S : Finset V) (E : Finset (V×V)) (A : Finset V) : Prop :=
  A ⊆ S ∧ ∑ v∈A, deg S E v ≤ E.card

def excess (S : Finset V) (E : Finset (V×V)) (d : ℕ) : ℤ :=
  ∑ v ∈ S, max 0 ((deg S E v:ℤ)-d)

def restrictEdges (E : Finset (V×V)) (S : Finset V) : Finset (V×V) :=
  E.filter (fun e => e.1 ∈ S ∧ e.2 ∈ S)

def edgeOf (u v : V) : V×V := (min u v,max u v)

def Connected (S : Finset V) (E : Finset (V×V)) : Prop :=
  ∀ u∈S, ∀ v∈S, Relation.ReflTransGen (Adj E) u v

theorem adj_symm {E : Finset (V×V)} {u v : V} : Adj E u v → Adj E v u := Or.symm

theorem adj_mem {S : Finset V} {E : Finset (V×V)} (h : GraphValid S E) {u v : V} (ha : Adj E u v) :
    u∈S ∧ v∈S ∧ u≠v := by
  rcases ha with he|he
  · exact ⟨(h _ he).1,(h _ he).2.1,ne_of_lt (h _ he).2.2⟩
  · exact ⟨(h _ he).2.1,(h _ he).1,ne_of_gt (h _ he).2.2⟩

theorem adj_iff_edge {S : Finset V} {E : Finset (V×V)} (h : GraphValid S E) (u v : V) :
    Adj E u v ↔ edgeOf u v∈E := by
  rcases le_total u v with hle|hle
  · simp [edgeOf,min_eq_left hle,max_eq_right hle,Adj]
    exact fun he => (not_lt_of_ge hle (h _ he).2.2).elim
  · simp [edgeOf,min_eq_right hle,max_eq_left hle,Adj]
    exact fun he => (not_lt_of_ge hle (h _ he).2.2).elim

theorem nbr_mem {S : Finset V} {E : Finset (V×V)} (h : GraphValid S E) (u v : V) :
    v∈nbr S E u ↔ Adj E u v := by
  simp only [nbr,mem_filter]
  exact ⟨And.right,fun he=>⟨(adj_mem h he).2.1,he⟩⟩

theorem deg_pos_iff {S : Finset V} {E : Finset (V×V)} {u : V} :
    1≤deg S E u ↔ ∃v∈S, Adj E u v := by
  unfold deg nbr
  have h : 1≤(S.filter (Adj E u)).card ↔ 0<(S.filter (Adj E u)).card:=by omega
  rw [h,card_pos]
  simp [Finset.Nonempty]

theorem restrict_valid {S T : Finset V} {E : Finset (V×V)} (h : GraphValid S E) :
    GraphValid T (restrictEdges E T) := by
  intro e he
  have hh:=mem_filter.mp he
  exact ⟨hh.2.1,hh.2.2,(h _ hh.1).2.2⟩

theorem restrict_adj {T : Finset V} {E : Finset (V×V)} {u v : V} :
    Adj (restrictEdges E T) u v ↔ u∈T ∧ v∈T ∧ Adj E u v := by
  simp only [Adj,restrictEdges,mem_filter]
  tauto

theorem td_mono {S : Finset V} {E F : Finset (V×V)} {D : Finset V} (h : TD S E D) (hef:E⊆F) :
    TD S F D := by
  refine ⟨h.1,?_⟩
  intro v hv
  obtain ⟨u,hu,hadj⟩:=h.2 v hv
  exact ⟨u,hu,hadj.imp (fun h=>hef h) (fun h=>hef h)⟩

end TotalAnnihilation
