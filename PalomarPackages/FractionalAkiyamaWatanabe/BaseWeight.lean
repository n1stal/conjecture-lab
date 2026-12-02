module
public import Cycle
public import BaseModel
@[expose] public section
namespace FractionalForest
open Finset BigOperators SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def baseCycleOK (q:Quad 12):Prop :=
  baseGraph.Adj q.1 q.2.1 ∧ baseGraph.Adj q.2.1 q.2.2.1 ∧
  baseGraph.Adj q.1 q.2.2.2 ∧ baseGraph.Adj q.2.2.2 q.2.2.1 ∧
  q.1≠q.2.2.1 ∧ q.2.1≠q.2.2.2

instance (q:Quad 12):Decidable (baseCycleOK q) :=
  inferInstanceAs (Decidable (
    baseGraph.Adj q.1 q.2.1 ∧ baseGraph.Adj q.2.1 q.2.2.1 ∧
    baseGraph.Adj q.1 q.2.2.2 ∧ baseGraph.Adj q.2.2.2 q.2.2.1 ∧
    q.1≠q.2.2.1 ∧ q.2.1≠q.2.2.2))

theorem base_cycles_valid : baseCycles.all (fun q=>decide (baseCycleOK q))=true := by decide +kernel

def selectBase (S:Finset BaseVertex)(v:BaseVertex):Bool := decide (v∈S)

theorem acyclic_base_good (S:Finset BaseVertex)(hs:(baseGraph.induce (S:Set BaseVertex)).IsAcyclic):
    good (selectBase S) baseCycles=true := by
  apply List.all_eq_true.mpr
  intro q hq
  have H : baseCycleOK q := of_decide_eq_true (List.all_eq_true.mp base_cycles_valid q hq)
  rcases H with ⟨hab,hbc,had,hdc,hac,hbd⟩
  change decide (qcount (selectBase S) q<4)=true
  apply decide_eq_true
  by_cases ha:q.1∈S <;> by_cases hb:q.2.1∈S <;> by_cases hc:q.2.2.1∈S <;>
    by_cases hd:q.2.2.2∈S <;> simp [qcount,quadList,selectBase,ha,hb,hc,hd]
  exact induced_no_four hs ha hb hc hd hab hbc had hdc hac hbd

theorem induced_base_weight_le (S:Finset BaseVertex)(hs:(baseGraph.induce (S:Set BaseVertex)).IsAcyclic):
    ∑ v∈S,baseW v≤23 := by
  have h:=base_certificate (selectBase S) (acyclic_base_good S hs)
  unfold baseWeight selectBase at h
  have heq : (∑ v:BaseVertex, if decide (v∈S) then baseW v else 0) = ∑ v∈S,baseW v := by
    simp
  rwa [heq] at h

end FractionalForest
