module

public import SmallListBound
public import SortedFinset
public import GraphCharge

@[expose] public section

namespace CazenaveRank
open SmallCert PolyCert Finset SimpleGraph
open scoped BigOperators
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def intWeight (v : V) : ℕ := lower[G.degree v]!

theorem int_score_bound (hpos : ∀ v : V,0<G.degree v)
    (u : V) (D : ℕ) (hD : G.degree u=D)
    (hD8 : D≤8) (hdeg : ∀ v,G.degree v≤D)
    (hN : G.neighborFinset u=univ.erase u) :
    let T : Finset V := univ.erase u
    let a : V→ℕ := fun v=>G.degree v-1
    let l := (T.val.map a).sort (·≤·)
    score D l ≤ ∑ v, intWeight G v * ∑ x∈G.neighborFinset v,intWeight G x := by
  classical
  dsimp only
  let T : Finset V := univ.erase u
  let a : V→ℕ := fun v=>G.degree v-1
  let l := (T.val.map a).sort (·≤·)
  let w := weightList l
  have hl : (l:Multiset ℕ)=T.val.map a := Multiset.sort_eq _ _
  have hsorted : l.Pairwise (·≤·) := Multiset.pairwise_sort _ _
  have hbound : ∀ d∈l,d≤7 := by
    intro d hd
    have hm : d∈T.val.map a := by rw [←hl]; exact Multiset.mem_coe.mpr hd
    obtain ⟨v,hv,rfl⟩ := Multiset.mem_map.mp hm
    dsimp [a]
    have := hdeg v
    omega
  have hw : ∀ v,lower[a v+1]! =intWeight G v := by
    intro v
    unfold intWeight a
    rw [Nat.sub_add_cancel (hpos v)]
  have hw' : (w.reverse:Multiset ℕ)=T.val.map (intWeight G) := by
    change ((weightList l).reverse:Multiset ℕ)=_
    rw [Multiset.coe_reverse]
    unfold weightList
    rw [←Multiset.map_coe,hl,Multiset.map_map]
    congr 1
    funext v
    exact hw v
  have hs : w.reverse.Pairwise (·≤·) := weight_reverse_sorted l hsorted hbound
  have hws : w.sum=∑ v∈T,intWeight G v := by
    rw [←List.sum_reverse,←Multiset.sum_coe,hw']
    rfl
  have hu : intWeight G u=lower[D]! := by unfold intWeight; rw [hD]
  have hrow : ∀ v∈T, intWeight G v * (lower[D]!+(w.reverse.take (a v)).sum) ≤
      intWeight G v * ∑ x∈G.neighborFinset v,intWeight G x := by
    intro v hv
    have hd : v≠u := (Finset.mem_erase.mp hv).1
    have hva : G.Adj v u := by
      rw [G.adj_comm]
      exact (G.mem_neighborFinset _ _).mp (hN.symm ▸ hv)
    have hmem : u∈G.neighborFinset v := (G.mem_neighborFinset _ _).mpr hva
    let N := (G.neighborFinset v).erase u
    have hsub : N⊆T := by intro x hx; exact mem_erase.mpr ⟨(mem_erase.mp hx).1,mem_univ _⟩
    have hnc : N.card=a v := by
      dsimp [N,a]
      rw [card_erase_of_mem hmem]
      rfl
    have hp := mapped_sorted_min T N (intWeight G) hsub w.reverse hs hw'
    rw [hnc] at hp
    have hsum := Finset.sum_erase_add (s:=G.neighborFinset v) (intWeight G) hmem
    change (∑ x∈N,intWeight G x)+intWeight G u = _ at hsum
    rw [←hsum,hu,add_comm]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hp _)
  have hr := Finset.sum_le_sum hrow
  have he := Finset.sum_erase_add (s:=(univ : Finset V))
    (fun v=>intWeight G v * ∑ x∈G.neighborFinset v,intWeight G x) (mem_univ u)
  change (∑ v∈T,intWeight G v * ∑ x∈G.neighborFinset v,intWeight G x) +
    intWeight G u * (∑ x∈G.neighborFinset u,intWeight G x) = _ at he
  rw [hN,hu,←hws] at he
  have hlist : (l.map fun d=>lower[d+1]!*(w.reverse.take d).sum).sum =
       ∑ v∈T,intWeight G v*(w.reverse.take (a v)).sum := by
    rw [sorted_map_sum T a _ l hl]
    apply Finset.sum_congr rfl
    intro v _
    rw [hw]
  change score D l ≤ _
  unfold score
  change 2*lower[D]!*w.sum + _ ≤ _
  rw [hlist,←he]
  simp only [Nat.mul_add,Finset.sum_add_distrib,←Finset.sum_mul,←hws] at hr
  rw [Nat.mul_comm w.sum lower[D]!] at hr
  rw [Nat.mul_assoc,two_mul]
  omega

end CazenaveRank
