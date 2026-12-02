module
public import BaseModel
public import RankForest
@[expose] public section
namespace FractionalForest
open Finset SimpleGraph
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def forestTypes : Fin 12 → Finset BaseVertex :=
  ![{0,1,2,3,4,5,8},{0,2,4,5,8,9},{0,2,5,6,8,9},
  {0,2,3,5,7,8,9},{0,1,2,5,8,9,10},{0,1,2,5,8,9,11},
  {0,2,3,5,8,9,11},{0,1,2,3,4,6,7,10,11},{1,3,4,5,6,7,10,11},
  {1,3,4,6,7,8,10,11},{1,2,3,4,6,7,9,10,11},{0,6,7,8,9,10,11}]

def forestRanks : Fin 12 → BaseVertex → ℕ :=
  ![![0,1,6,2,3,4,7,8,5,9,10,11],![0,6,5,7,1,2,8,9,3,4,10,11],
    ![0,6,5,7,8,2,1,9,3,4,10,11],![0,7,3,1,8,4,9,5,6,2,10,11],
    ![0,1,3,7,8,5,9,10,6,2,4,11],![0,1,3,7,8,5,9,10,6,2,11,4],
    ![0,7,3,1,8,5,9,10,6,2,11,4],![0,1,5,2,3,9,4,8,10,11,6,7],
    ![8,0,9,1,2,3,4,5,10,11,6,7],![8,0,9,1,2,10,4,5,3,11,6,7],
    ![9,0,5,2,3,10,4,8,11,1,6,7],![0,7,8,9,10,11,1,4,2,3,5,6]]

theorem forest_ranks_inj : ∀ i:Fin 12, ∀ a b:BaseVertex,
    forestRanks i a = forestRanks i b → a=b := by decide +kernel

theorem forest_ranks_property : ∀ i:Fin 12, ∀ a b c:BaseVertex,
    a∈forestTypes i → b∈forestTypes i → c∈forestTypes i →
    baseGraph.Adj a b → baseGraph.Adj a c →
    forestRanks i b < forestRanks i a → forestRanks i c < forestRanks i a → b=c := by decide +kernel

theorem forestTypes_acyclic (i:Fin 12) :
    (baseGraph.induce (↑(forestTypes i):Set BaseVertex)).IsAcyclic := by
  apply acyclic_of_rank _ (fun v=>forestRanks i v.val)
  · intro u v h
    exact Subtype.ext (forest_ranks_inj i u.val v.val h)
  · intro a b c hab hac hb hc
    exact Subtype.ext (forest_ranks_property i a.val b.val c.val a.property b.property c.property hab hac hb hc)

def slotType : Fin 37 → Fin 12 :=
  ![0,0,0,0,0,1,1,1,2,2,3,3,4,4,5,6,7,8,8,8,8,8,8,8,9,10,10,10,10,10,10,11,11,11,11,11,11]

def slotForest (i:Fin 37) : Finset BaseVertex := forestTypes (slotType i)

theorem slotForest_acyclic (i:Fin 37) :
    (baseGraph.induce (↑(slotForest i):Set BaseVertex)).IsAcyclic :=
  forestTypes_acyclic _

theorem slot_coverage : ∀ v:BaseVertex, (univ.filter (fun i:Fin 37=>v∈slotForest i)).card=23 := by decide +kernel

end FractionalForest
