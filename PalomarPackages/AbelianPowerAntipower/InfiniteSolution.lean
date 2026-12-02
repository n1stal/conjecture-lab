module
public import RamseyGrid
public import WordBridge
@[expose] public section
namespace AbelianDichotomy

/-- Every sequence of prefix values in any additive commutative group has
 arbitrarily long equal-increment progressions or arbitrarily long progressions
 with pairwise distinct increments. No torsion-freeness or finite alphabet
 assumption is required. -/
theorem additive_power_antipower_dichotomy {A:Type*} [hA:AddCommGroup A](f:ℕ→A):
    (∀m,AddPower f m) ∨ (∀k,AddAnti f k) := by
  classical
  by_cases h : ∀k,AddAnti f k
  · exact Or.inr h
  · obtain ⟨k,hk⟩:=not_forall.mp h
    have hNo:NoAnti f k := by
      intro t n hn hI
      exact hk ⟨t,n,hn,hI⟩
    left
    intro m
    obtain ⟨t,n,hn,hp⟩:=long_progression f k (k*m+k) hNo
    exact progression_power f k m t n hn hNo hp

/-- Affirmative answer to Fici–Postic–Silva Problem 1, equivalently
 Fici–Puzynina Problem 14, on abelian powers and antipowers. -/
theorem abelian_power_antipower_dichotomy {α:Type*}[hDec:DecidableEq α](w:ℕ→α):
    (∀m,AbelianPower w m) ∨ (∀k,AbelianAntiPower w k) :=
  word_dichotomy_from_additive additive_power_antipower_dichotomy w

end AbelianDichotomy
#print axioms AbelianDichotomy.additive_power_antipower_dichotomy
#print axioms AbelianDichotomy.abelian_power_antipower_dichotomy
