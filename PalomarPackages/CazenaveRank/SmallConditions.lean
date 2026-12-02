module

public import SmallGraphScore
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
@[expose] public section

namespace CazenaveRank
open Finset SimpleGraph
open scoped BigOperators
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (hpos : ∀ v : V,0<G.degree v)

include hpos in
theorem small_list_valid (u : V) (D : ℕ) (hD : G.degree u=D)
    (hcard : Fintype.card V=D+1) (hN : G.neighborFinset u=univ.erase u)
    (hdeg : ∀ v,G.degree v≤D) (f : V→V) (hf : Function.Injective f)
    (hAdj : ∀ v,G.Adj v (f v)) :
    let T : Finset V := univ.erase u
    let a : V→ℕ := fun v=>G.degree v-1
    let l := (T.val.map a).sort (·≤·)
    l.length=D ∧ l.Pairwise (·≤·) ∧ (∀ d∈l,d<D) ∧
      l.count 0≤1 ∧ l.sum%2=0 := by
  classical
  dsimp only
  let T : Finset V := univ.erase u
  let a : V→ℕ := fun v=>G.degree v-1
  let l := (T.val.map a).sort (·≤·)
  have hT : T.card=D := by dsimp [T]; rw [card_erase_of_mem (mem_univ _),card_univ,hcard]; omega
  have hL : (l:Multiset ℕ)=T.val.map a := Multiset.sort_eq _ _
  have hlen : l.length=D := by dsimp [l]; rw [Multiset.length_sort,Multiset.card_map]; exact hT
  have hsorted : l.Pairwise (·≤·) := Multiset.pairwise_sort _ _
  have hbound : ∀ d∈l,d<D := by
    intro d hd
    have hm : d∈T.val.map a := by rw [←hL]; exact Multiset.mem_coe.mpr hd
    obtain ⟨v,hv,rfl⟩ := Multiset.mem_map.mp hm
    dsimp [a]
    have := hdeg v
    have := hpos v
    omega
  have hleaf : ∀ v∈T, 0=a v→f v=u := by
    intro v hv hz
    have h1 : G.degree v=1 := by dsimp [a] at hz; have := hpos v; omega
    have hvu : G.Adj v u := by
      rw [G.adj_comm]; exact (G.mem_neighborFinset _ _).mp (hN.symm ▸ hv)
    obtain ⟨j,hj,huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp h1
    exact (huniq _ (hAdj v)).trans (huniq _ hvu).symm
  have hz : l.count 0≤1 := by
    rw [←Multiset.coe_count,hL,Multiset.count_map]
    change (T.filter fun v=>0=a v).card≤1
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨hxT,hx0⟩ := mem_filter.mp hx
    obtain ⟨hyT,hy0⟩ := mem_filter.mp hy
    exact hf ((hleaf x hxT hx0).trans (hleaf y hyT hy0).symm)
  have hsum : l.sum=∑ v∈T,a v := by rw [←Multiset.sum_coe,hL]; rfl
  have hdegSum := G.sum_degrees_eq_twice_card_edges
  have hsplit := Finset.sum_erase_add (s:=(univ : Finset V)) (fun v=>G.degree v) (mem_univ u)
  change (∑ v∈T,G.degree v)+G.degree u=_ at hsplit
  have hs : ∑ v∈T,G.degree v = (∑ v∈T,a v)+T.card := by
    have eq : ∀ v∈T,G.degree v=a v+1 := by intro v _; dsimp [a]; have := hpos v; omega
    rw [Finset.sum_congr rfl eq,Finset.sum_add_distrib]
    simp
  rw [hD,hs,hT,hdegSum] at hsplit
  refine ⟨hlen,hsorted,hbound,hz,?_⟩
  rw [hsum]
  omega
end CazenaveRank
