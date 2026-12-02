module
public import TreeCheck
@[expose] public section
namespace HypergraphActivities
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def G : Graph 5 4 := {(0,1),(0,3),(1,0),(1,2),(2,0),(2,1),
  (3,0),(3,1),(3,2),(3,3),(4,2),(4,3)}
def cycNext {α : Type} [DecidableEq α] (l : List α) (x : α) : α :=
  (l ++ l).getD (l.idxOf x + 1) x

def violetOrder (v : Fin 5) : List (Fin 4) :=
  match v.val with
  | 0 => [3,1]
  | 1 => [2,0]
  | 2 => [0,1]
  | 3 => [2,3,0,1]
  | _ => [2,3]

def emeraldOrder (e : Fin 4) : List (Fin 5) :=
  match e.val with
  | 0 => [1,2,3]
  | 1 => [3,2,0]
  | 2 => [3,4,1]
  | _ => [4,3,0]

def rot (d : Dart 5 4) : Dart 5 4 :=
  if d.1 then (true,(cycNext (emeraldOrder d.2.2) d.2.1,d.2.2))
  else (false,(d.2.1,cycNext (violetOrder d.2.1) d.2.2))

def base : Dart 5 4 := (false,(3,1))
def o : Node 5 4 := .inl 3

theorem valid_ribbon : RibbonValid G rot base := by
  refine ⟨by decide, by decide, ?_⟩
  change ∀ d ∈ dartSet G, ∀ e ∈ dartSet G, origin d = origin e →
    ∃ k : Fin 24, (rot^[k.val]) d = e
  decide

def TA : Graph 5 4 := {(0,3),(1,2),(2,0),(2,1),(3,1),(3,2),(3,3),(4,3)}
def TB : Graph 5 4 := {(0,1),(0,3),(1,0),(1,2),(2,0),(3,1),(3,2),(4,2)}
def TC : Graph 5 4 := {(0,3),(1,2),(2,0),(2,1),(3,1),(3,2),(4,2),(4,3)}
def TD : Graph 5 4 := {(0,3),(1,0),(1,2),(2,0),(3,1),(3,2),(3,3),(4,3)}
def TE : Graph 5 4 := {(0,3),(1,0),(1,2),(2,0),(2,1),(3,1),(3,3),(4,3)}
def TF : Graph 5 4 := {(0,1),(0,3),(1,0),(2,0),(3,0),(3,1),(3,2),(4,2)}

theorem tree_A : (incGraph TA).IsTree := (treeB_iff TA o).mp (by decide)
theorem tree_B : (incGraph TB).IsTree := (treeB_iff TB o).mp (by decide)
theorem tree_C : (incGraph TC).IsTree := (treeB_iff TC o).mp (by decide)
theorem tree_D : (incGraph TD).IsTree := (treeB_iff TD o).mp (by decide)
theorem tree_E : (incGraph TE).IsTree := (treeB_iff TE o).mp (by decide)
theorem tree_F : (incGraph TF).IsTree := (treeB_iff TF o).mp (by decide)

theorem connected_G : (incGraph G).Connected := by
  apply (reach_connected_iff G o).mp
  decide

theorem jaeger_A : emeraldJaeger G rot base TA := by
  refine ⟨by decide,tree_A,?_,?_⟩
  · unfold TourValid; decide
  · decide

theorem jaeger_B : emeraldJaeger G rot base TB := by
  refine ⟨by decide,tree_B,?_,?_⟩
  · unfold TourValid; decide
  · decide

theorem jaeger_C : emeraldJaeger G rot base TC := by
  refine ⟨by decide,tree_C,?_,?_⟩
  · unfold TourValid; decide
  · decide

theorem hA : hypertree G (ht TA) := ⟨TA,by decide,tree_A,rfl⟩
theorem hB : hypertree G (ht TB) := ⟨TB,by decide,tree_B,rfl⟩
theorem hC : hypertree G (ht TC) := ⟨TC,by decide,tree_C,rfl⟩

theorem trans_A10 : hypertree G (transfer (ht TA) 1 0) := ⟨TD,by decide,tree_D,by decide⟩
theorem trans_A20 : hypertree G (transfer (ht TA) 2 0) := ⟨TE,by decide,tree_E,by decide⟩
theorem trans_A32 : hypertree G (transfer (ht TA) 3 2) := ⟨TC,by decide,tree_C,by decide⟩
theorem trans_B20 : hypertree G (transfer (ht TB) 2 0) := ⟨TF,by decide,tree_F,by decide⟩
theorem trans_C23 : hypertree G (transfer (ht TC) 2 3) := ⟨TA,by decide,tree_A,by decide⟩

theorem emb_A0 : ¬externalActive G (ht TA) (embBefore G TA rot base) 0 := by
  intro h
  exact h 1 (by unfold embBefore; decide) trans_A10

theorem emb_A2 : ¬internalActive G (ht TA) (embBefore G TA rot base) 2 := by
  intro h
  exact h 0 (by unfold embBefore; decide) trans_A20

theorem emb_A3 : ¬internalActive G (ht TA) (embBefore G TA rot base) 3 := by
  intro h
  exact h 2 (by unfold embBefore; decide) trans_A32

theorem emb_B0 : ¬externalActive G (ht TB) (embBefore G TB rot base) 0 := by
  intro h
  exact h 2 (by unfold embBefore; decide) trans_B20

theorem emb_C3 : ¬externalActive G (ht TC) (embBefore G TC rot base) 3 := by
  intro h
  exact h 2 (by unfold embBefore; decide) trans_C23

end HypergraphActivities
