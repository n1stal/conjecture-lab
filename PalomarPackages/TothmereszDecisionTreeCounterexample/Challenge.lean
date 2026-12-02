module
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.List.GetD
@[expose] public section

namespace HypergraphActivities
open Finset

abbrev Edge (n m : ℕ) := Fin n × Fin m
abbrev Node (n m : ℕ) := Sum (Fin n) (Fin m)
abbrev Dart (n m : ℕ) := Bool × Edge n m
abbrev Graph (n m : ℕ) := Finset (Edge n m)
abbrev HTree (m : ℕ) := Fin m → ℤ

def edgeVerts {n m : ℕ} (e : Edge n m) : Sym2 (Node n m) := s(Sum.inl e.1, Sum.inr e.2)

def adj {n m : ℕ} (G : Graph n m) : Node n m → Node n m → Prop
  | .inl v, .inr e => (v,e) ∈ G
  | .inr e, .inl v => (v,e) ∈ G
  | _, _ => False

instance {n m : ℕ} (G : Graph n m) : DecidableRel (adj G) := fun u v => by
  rcases u with u|u <;> rcases v with v|v <;> simp only [adj] <;> infer_instance

def incGraph {n m : ℕ} (G : Graph n m) : SimpleGraph (Node n m) where
  Adj := adj G
  symm := ⟨by intro a b; cases a <;> cases b <;> simp [adj]⟩
  loopless := ⟨by intro a; cases a <;> simp [adj]⟩

instance {n m : ℕ} (G : Graph n m) : DecidableRel (incGraph G).Adj := fun u v => by change Decidable (adj G u v); infer_instance

def ht {n m : ℕ} (T : Graph n m) : HTree m := fun e => ((T.filter fun ve => ve.2 = e).card : ℤ) - 1

def hypertree {n m : ℕ} (G : Graph n m) (h : HTree m) : Prop :=
  ∃ T : Graph n m, T ⊆ G ∧ (incGraph T).IsTree ∧ ht T = h

def dartSet {n m : ℕ} (G : Graph n m) : Finset (Dart n m) :=
  univ.filter fun d => d.2 ∈ G

def origin {n m : ℕ} (d : Dart n m) : Node n m :=
  if d.1 then .inr d.2.2 else .inl d.2.1

def flip {n m : ℕ} (d : Dart n m) : Dart n m := (!d.1, d.2)

def RibbonValid {n m : ℕ} (G : Graph n m) (rot : Dart n m → Dart n m) (base : Dart n m) : Prop :=
  base ∈ dartSet G ∧
  (∀ d ∈ dartSet G, rot d ∈ dartSet G ∧ origin (rot d) = origin d) ∧
  ∀ d ∈ dartSet G, ∀ e ∈ dartSet G, origin d = origin e →
    ∃ k : Fin (2 * G.card), (rot^[k.val]) d = e

def step {n m : ℕ} (T : Graph n m) (rot : Dart n m → Dart n m) (d : Dart n m) : Dart n m :=
  rot (if d.2 ∈ T then flip d else d)

def tour {n m : ℕ} (G T : Graph n m) (rot : Dart n m → Dart n m) (base : Dart n m) : List (Dart n m) :=
  (List.range (2 * G.card)).map fun k => ((step T rot)^[k]) base

def TourValid {n m : ℕ} (G T : Graph n m) (rot : Dart n m → Dart n m) (base : Dart n m) : Prop :=
  (tour G T rot base).Nodup ∧ (tour G T rot base).toFinset = dartSet G ∧
  ((step T rot)^[2 * G.card]) base = base

def emeraldJaeger {n m : ℕ} (G : Graph n m) (rot : Dart n m → Dart n m) (base : Dart n m) (T : Graph n m) : Prop :=
  T ⊆ G ∧ (incGraph T).IsTree ∧ TourValid G T rot base ∧
  ∀ e ∈ G \ T, (tour G T rot base).idxOf (true,e) < (tour G T rot base).idxOf (false,e)

def firstEmerald {n m : ℕ} (G T : Graph n m) (rot : Dart n m → Dart n m) (base : Dart n m) (e : Fin m) : ℕ :=
  (tour G T rot base).findIdx fun d => d.1 && d.2.2 == e

def transfer {m : ℕ} (h : HTree m) (e f : Fin m) : HTree m :=
  fun i => h i - (if i = e then 1 else 0) + (if i = f then 1 else 0)

def internalActive {n m : ℕ} (G : Graph n m) (h : HTree m) (before : Fin m → Fin m → Prop) (e : Fin m) : Prop :=
  ∀ f, before f e → ¬hypertree G (transfer h e f)

def externalActive {n m : ℕ} (G : Graph n m) (h : HTree m) (before : Fin m → Fin m → Prop) (e : Fin m) : Prop :=
  ∀ f, before f e → ¬hypertree G (transfer h f e)

def embBefore {n m : ℕ} (G T : Graph n m) (rot : Dart n m → Dart n m) (base : Dart n m) : Fin m → Fin m → Prop :=
  fun e f => firstEmerald G T rot base e < firstEmerald G T rot base f

def ctBefore {m : ℕ} (o : Equiv.Perm (Fin m)) : Fin m → Fin m → Prop :=
  fun e f => o.symm e < o.symm f

/-- Any decision tree reading a coordinate value at each internal node induces such an order family.
The first label is common and later labels depend only on the preceding labeled coordinate values. -/
def ctCompatible {n m : ℕ} (G : Graph n m) (F : HTree m → Equiv.Perm (Fin m)) : Prop :=
  ∀ h g, hypertree G h → hypertree G g → ∀ i : Fin m,
    (∀ j : Fin m, j < i → F h j = F g j ∧ h (F h j) = g (F h j)) → F h i = F g i

def realizesEmbedding {n m : ℕ} (G : Graph n m) (rot : Dart n m → Dart n m) (base : Dart n m)
    (F : HTree m → Equiv.Perm (Fin m)) : Prop :=
  ∀ T, emeraldJaeger G rot base T → ∀ e,
    (internalActive G (ht T) (ctBefore (F (ht T))) e ↔ internalActive G (ht T) (embBefore G T rot base) e) ∧
    (externalActive G (ht T) (ctBefore (F (ht T))) e ↔ externalActive G (ht T) (embBefore G T rot base) e)
end HypergraphActivities

namespace HypergraphActivities

/-- A (more permissive) adaptive tree reads a coordinate and branches on its value.
The source Definition 17 uses finitely many children (0 through the maximum possible
coordinate). Such trees are instances of this model by padding unused children with leaves. -/
inductive DecisionTree (m : ℕ) where
  | leaf : DecisionTree m
  | node (e : Fin m) (children : ℤ → DecisionTree m) : DecisionTree m

def readDecision {m : ℕ} : DecisionTree m → HTree m → List (Fin m)
  | .leaf, _ => []
  | .node e children, h => e :: readDecision (children (h e)) h

def decisionOrder {n m : ℕ} (G : Graph n m) (D : DecisionTree m)
    (F : HTree m → Equiv.Perm (Fin m)) : Prop :=
  ∀ h, hypertree G h → ∀ i : Fin m, (readDecision D h)[i.val]? = some (F h i)
end HypergraphActivities

namespace HypergraphActivities

theorem tothmeresz_problem62_no_decision_tree :
    ∃ (G : Graph 5 4) (rot : Dart 5 4 → Dart 5 4) (base : Dart 5 4),
      (incGraph G).Connected ∧ RibbonValid G rot base ∧
      ¬ ∃ (D : DecisionTree 4) (F : HTree 4 → Equiv.Perm (Fin 4)),
        decisionOrder G D F ∧ realizesEmbedding G rot base F := by
  sorry

end HypergraphActivities
