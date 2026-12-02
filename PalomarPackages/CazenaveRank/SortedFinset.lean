module

public import Mathlib.Data.Multiset.MapFold
public import ListMin
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace CazenaveRank
set_option linter.unusedSectionVars false
open Finset
variable {V : Type*} [DecidableEq V]

theorem mapped_sorted_min (T N : Finset V) (w : V→ℕ) (hN : N⊆T)
    (l : List ℕ) (hs : l.Pairwise (·≤·))
    (he : (l:Multiset ℕ)=T.val.map w) :
    (l.take N.card).sum ≤ ∑ v∈N,w v := by
  let s := (N.val.map w).sort (·≤·)
  have hm : (s:Multiset ℕ)=N.val.map w := Multiset.sort_eq _ _
  have hsub : (s:Multiset ℕ)≤(l:Multiset ℕ) := by
    rw [hm,he]
    exact Multiset.map_le_map (Finset.val_le_iff.mpr hN)
  have hsp := Multiset.coe_le.mp hsub
  have hss : s.Pairwise (·≤·) := Multiset.pairwise_sort _ _
  have hsl := List.sublist_of_subperm_of_pairwise hsp hss hs
  have hl : s.length=N.card := by
    dsimp [s]
    rw [Multiset.length_sort,Multiset.card_map]
    rfl
  have hh := sorted_take_min hsl hs
  rw [hl] at hh
  have hsum : s.sum = ∑ v∈N,w v := by
    rw [←Multiset.sum_coe,hm]
    rfl
  rwa [hsum] at hh

theorem sorted_map_sum (s : Finset V) (a : V→ℕ) (f : ℕ→ℕ)
    (l : List ℕ) (h : (l:Multiset ℕ)=s.val.map a) :
    (l.map f).sum=∑ v∈s,f (a v) := by
  rw [←Multiset.sum_coe,←Multiset.map_coe,h,Multiset.map_map]
  rfl

end CazenaveRank
