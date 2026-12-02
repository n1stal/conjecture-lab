module
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Int.Basic
@[expose] public section
namespace Mizzi
open SimpleGraph Equiv

def next {k : ℕ} (hk : 0 < k) (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩

def CycleAt {V : Type*} (A : V → V → Prop) {k : ℕ} (hk : 0<k) (f : Fin k → V) : Prop :=
  Function.Injective f ∧ ∀ i, A (f i) (f (next hk i))

def HasCycle {V : Type*} (A : V → V → Prop) (k : ℕ) : Prop :=
  ∃ hk : 0<k, ∃ f : Fin k → V, CycleAt A hk f

def HasTwo {V : Type*} (A : V → V → Prop) (k : ℕ) : Prop :=
  ∃ hk : 0<k, ∃ f g : Fin k → V, CycleAt A hk f ∧ CycleAt A hk g ∧ ∀ i j, f i ≠ g j

def TFIso {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ a b : V≃W, ∀ u v, G.Adj u v ↔ H.Adj (a u) (b v)

def OrdinaryIso {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ e : V≃W, ∀ u v, G.Adj u v ↔ H.Adj (e u) (e v)

def Asymmetric {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ ∃ e : V≃V, (∀ u v, G.Adj u v ↔ G.Adj (e u) (e v)) ∧ ∃ v, e v ≠ v

def UnstableTF {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ a b : V≃V, a≠b ∧ ∀ u v, G.Adj u v ↔ G.Adj (a u) (b v)

def CDC {V : Type*} (G : SimpleGraph V) : SimpleGraph (V×Bool) where
  Adj x y := G.Adj x.1 y.1 ∧ x.2≠y.2
  symm := ⟨by intro x y h; exact ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun x h=>h.2 rfl⟩

def NonBipartite {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ ∃ c : V→Bool, ∀ u v, G.Adj u v → c u≠c v

def ProductAuto {V : Type*} (G : SimpleGraph V) (e : (V×Bool)≃(V×Bool)) : Prop :=
  ∃ a : V≃V, (∀ u v, G.Adj u v ↔ G.Adj (a u) (a v)) ∧
    ∃ flip : Bool, ∀ u b, e (u,b)=(a u, Bool.xor b flip)

def CDCUnstable {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ e : (V×Bool)≃(V×Bool), (∀ u v,(CDC G).Adj u v ↔ (CDC G).Adj (e u) (e v)) ∧
    ¬ ProductAuto G e

theorem mizzi_cousins_conjecture {V W : Type*} [hFinite : Finite V] (G : SimpleGraph V) (H : SimpleGraph W)
    (hconn : G.Connected) (hnb : NonBipartite G)
    (h : OrdinaryIso (CDC G) (CDC H)) (hno : ¬ OrdinaryIso G H) :
    ∃ k : ℕ,3≤k ∧ k%2=1 ∧
      ((HasTwo G.Adj k ∧ HasCycle H.Adj (2*k)) ∨
      (HasTwo H.Adj k ∧ HasCycle G.Adj (2*k))) := by
  sorry

theorem mizzi_unstable_conjecture {V : Type*} [hFinite : Finite V] (G : SimpleGraph V)
    (hconn : G.Connected) (hnb : NonBipartite G) (ha : Asymmetric G)
    (hu : CDCUnstable G) :
    ∃ k : ℕ,3≤k ∧ k%2=1 ∧ HasCycle G.Adj k ∧ HasCycle G.Adj (2*k) := by
  sorry

end Mizzi
