module

public import Mathlib.Tactic.IntervalCases
public import SmallCert
public import ListMin

@[expose] public section

namespace CazenaveRank.SmallCert
open PolyCert
theorem small_score (D : ℕ) (h2 : 2≤D) (h8 : D≤8) (l : List ℕ)
    (hlen : l.length = D) (hs : l.Pairwise (·≤·))
    (hb : ∀ d∈l,d<D) (hzero : l.count 0≤1) (heven : l.sum%2=0) :
    score D l ≥ threshold (D+1)*K := by
  have hm := sortedLists_complete D 0 l hs (fun d hd => ⟨Nat.zero_le _, hb d hd⟩)
  rw [hlen] at hm
  have hv : (sortedLists D D 0).all (ok D) = true := by
    interval_cases D
    · exact small2
    · exact small3
    · exact small4
    · exact small5
    · exact small6
    · exact small7
    · exact small8
  have hh := List.all_eq_true.mp hv l hm
  simpa [ok,valid,hzero,heven] using hh

theorem weight_antitone (a b : ℕ) (hab : a≤b) (hb : b≤7) :
    lower[b+1]! ≤ lower[a+1]! := by
  interval_cases b <;> interval_cases a <;> decide

theorem weight_reverse_sorted (l : List ℕ) (hs : l.Pairwise (·≤·))
    (hb : ∀ d∈l,d≤7) : (weightList l).reverse.Pairwise (·≤·) := by
  rw [List.pairwise_reverse]
  unfold weightList
  rw [List.pairwise_map]
  exact (hs.imp_of_mem (fun {a b} ha hb' hab => weight_antitone a b hab (hb b hb')))

end CazenaveRank.SmallCert

