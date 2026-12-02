module

public import GraphCharge
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

namespace CazenaveRank
open Finset SimpleGraph
open scoped BigOperators
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def edgeWeight : Sym2 V→ℝ :=
  Sym2.lift ⟨weight G,fun a b=>by unfold weight; rw [mul_comm]⟩

theorem edgeWeight_pair (u v : V) :
    edgeWeight G s(u,v)=1/Real.sqrt ((G.degree u:ℝ)*(G.degree v:ℝ)) := by
  unfold edgeWeight
  rw [Sym2.lift_mk]
  change 1/(Real.sqrt (G.degree u:ℝ)*Real.sqrt (G.degree v:ℝ))=_
  rw [Real.sqrt_mul (by positivity)]

theorem randic_eq_edge_sum : randic G = ∑ e∈G.edgeFinset,edgeWeight G e := by
  classical
  let f : G.Dart→ℝ := fun d=>weight G d.fst d.snd
  have h₁ : (∑ v,row G v)=∑ d:G.Dart,f d := by
    rw [←sum_fiberwise (univ : Finset G.Dart) (fun d:G.Dart=>d.fst) f]
    apply sum_congr rfl
    intro v _
    rw [G.dart_fst_fiber v,sum_image (G.dartOfNeighborSet_injective v).injOn]
    unfold row
    rw [Finset.sum_subtype (G.neighborFinset v) (fun x=>(G.mem_neighborFinset v x)) (weight G v)]
    rfl
  have h₂ : ∀ d:G.Dart,f d=edgeWeight G d.edge := by
    intro d
    unfold f edgeWeight Dart.edge
    rw [Sym2.lift_mk]
  have hh : (∑ d:G.Dart,f d)=∑ e∈G.edgeFinset,2*edgeWeight G e := by
    rw [←sum_fiberwise_of_maps_to (s:=(univ : Finset G.Dart)) (t:=G.edgeFinset)
      (g:=Dart.edge) (fun d _=>G.mem_edgeFinset.mpr d.edge_mem) f]
    apply sum_congr rfl
    intro e he
    rw [show (∑ d∈(univ : Finset G.Dart).filter (fun d=>d.edge=e),f d)=
      ∑ d∈(univ : Finset G.Dart).filter (fun d=>d.edge=e),edgeWeight G e by
      apply sum_congr rfl
      intro d hd
      rw [h₂ d,(mem_filter.mp hd).2]]
    rw [sum_const,nsmul_eq_mul]
    have hcard := G.dart_edge_fiber_card e (G.mem_edgeFinset.mp he)
    change (({d : G.Dart | d.edge=e} : Finset G.Dart).card:ℝ)*edgeWeight G e=_
    rw [hcard]
    norm_num
  unfold randic
  rw [h₁,hh,←mul_sum]
  ring

end CazenaveRank
#print axioms CazenaveRank.randic_eq_edge_sum
