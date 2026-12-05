module
public import DEF1978Final
public import DEF1978FourUpper
public import DEF1978FourOdd

@[expose] public section
noncomputable section
namespace DezaErdosFrankl1978

/-- Exact eventual extremal value in the historic q=2,k=4,L={2} instance,
on actual n-element grounds, including odd n. The universal upper uses
no assumption on stars or the structure of the input family. -/
theorem four_exact_eventually (n : ℕ) (hn : 193≤n) :
    (∀ F : Finset (Finset (Fin n)), Uniform 4 F → TripleGood {2} F →
      F.card≤n-1) ∧
    (∃ F : Finset (Finset (Fin n)), Uniform 4 F ∧ TripleGood {2} F ∧
      F.card=n-1) := by
  constructor
  · intro F hu hg
    have h := four_upper F hu hg (by simpa only [Fintype.card_fin] using hn)
    simpa only [Fintype.card_fin] using h
  · by_cases h : n%2=0
    · let m := (n-8)/2
      have he : 8+2*m=n := by dsimp [m]; omega
      obtain ⟨F,hu,hg,hc⟩ := four_even_lower m
      let e : Fin (8+2*m) ↪ Fin n := (finCongr he).toEmbedding
      refine ⟨mapFamily e F,mapFamily_uniform e hu,mapFamily_tripleGood e hg,?_⟩
      rw [mapFamily_card,hc,he]
    · let m := (n-7)/2
      have he : 7+2*m=n := by dsimp [m]; omega
      let e : OddGround m ↪ Fin n :=
        ((Fintype.equivFin (OddGround m)).trans
          (finCongr ((oddGround_card m).trans he))).toEmbedding
      refine ⟨mapFamily e (oddFamily m),
        mapFamily_uniform e (oddFamily_uniform m),
        mapFamily_tripleGood e (oddFamily_triple m),?_⟩
      rw [mapFamily_card,oddFamily_card,he]

#print axioms four_exact_eventually

end DezaErdosFrankl1978
