module
public import Radix
public import Mathlib.Order.Lattice.Nat

@[expose] public section
namespace RobustSumset
open Finset

def robustCandidates (A B : Finset ℤ) : Set ℕ :=
  {s | ∃ X⊆A, ∃ Y⊆B, A.card≤2*X.card ∧ B.card≤2*Y.card ∧ s=(sumset X Y).card}

noncomputable def robustMinimum (A B : Finset ℤ) : ℕ := sInf (robustCandidates A B)

theorem robustCandidates_nonempty (A B:Finset ℤ) : (robustCandidates A B).Nonempty := by
  refine ⟨(sumset A B).card,A,Finset.Subset.refl _,B,Finset.Subset.refl _,by omega,by omega,rfl⟩

theorem robustMinimum_attained (A B:Finset ℤ) :
    ∃ X⊆A, ∃ Y⊆B, A.card≤2*X.card ∧ B.card≤2*Y.card ∧
      robustMinimum A B=(sumset X Y).card := Nat.sInf_mem (robustCandidates_nonempty A B)

theorem robustMinimum_le (A B X Y:Finset ℤ)(hX:X⊆A)(hY:Y⊆B)
    (hx:A.card≤2*X.card)(hy:B.card≤2*Y.card) :
    robustMinimum A B≤(sumset X Y).card :=
  Nat.sInf_le ⟨X,hX,Y,hY,hx,hy,rfl⟩

theorem robust_cube_lower (d:ℕ)
    (h:∀ A B:Finset (Word 2 d), 2^d≤2*A.card → 2^d≤2*B.card →
      (3:ℝ)^d/6 ≤ ((A.product B).image (fun p=>bitSum p.1 p.2)).card) :
    (3:ℝ)^d/6 ≤ (robustMinimum (cube d) (cube d):ℝ) := by
  obtain ⟨X,hX,Y,hY,hx,hy,he⟩ := robustMinimum_attained (cube d) (cube d)
  rw [cube_card] at hx hy
  rw [he,←wordPreimage_image X hX,←wordPreimage_image Y hY,wordSum_card]
  change (3:ℝ)^d/6 ≤ ((wordPreimage (d:=d) X).product (wordPreimage (d:=d) Y) |>.image (fun p=>bitSum p.1 p.2)).card
  apply h
  · rw [wordPreimage_card X hX]; exact hx
  · rw [wordPreimage_card Y hY]; exact hy

theorem robust_cube_upper (d:ℕ) :
    robustMinimum (cube d) (cube d) ≤ 3^d := by
  calc
    robustMinimum (cube d) (cube d) ≤ (sumset (cube d) (cube d)).card :=
      robustMinimum_le _ _ _ _ (Finset.Subset.refl _) (Finset.Subset.refl _) (by omega) (by omega)
    _ = (wordSum (univ : Finset (Word 2 d)) univ).card := by rw [cube,wordSum_card]
    _ ≤ 3^d := by
      rw [←word_card]
      exact card_le_univ _

theorem cube_transport_upper {d:ℕ}(B:Finset ℤ)(hB:B⊆cube d)
    (h: (wordSum (univ : Finset (Word 2 d)) (wordPreimage (d:=d) B)).card < robustMinimum (cube d) (cube d)) :
    (sumset (cube d) B).card < robustMinimum (cube d) (cube d) := by
  change (sumset ((univ : Finset (Word 2 d)).image radix) B).card < _
  rw [←wordPreimage_image B hB,wordSum_card]
  exact h

/-- The exact positive-n version of Question 7 in Bollobás–Leader–Tiba 2025.
The robust minimum is over subsets of each of the original two sets, with
at least half of the original cardinality. -/
def Question7 : Prop :=
  ∃ c:ℝ, 0<c ∧ ∀ A B:Finset ℤ, A.card=B.card → 0<A.card →
    ∃ B'⊆B, (B'.card:ℝ)≤c*(robustMinimum A B:ℝ)/(A.card:ℝ) ∧
      robustMinimum A B≤(sumset A B').card

#print axioms robust_cube_lower
#print axioms robust_cube_upper
end RobustSumset
