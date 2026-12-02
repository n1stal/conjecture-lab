module
public import Model
@[expose] public section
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
