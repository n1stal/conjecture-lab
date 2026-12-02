module

public import GridUpper
public import GridNormalize
public import GridCase1_2
public import GridCase1_3
public import GridCase1_4
public import GridCase1_5
public import GridCase1_6
public import GridCase1_8
public import GridCase1_9
public import GridCase1_10
public import GridCase1_12
public import GridCase1_13
public import GridCase1_14
public import GridCase1_16
public import GridCase2_4
public import GridCase2_6
public import GridCase2_8
public import GridCase2_10

@[expose] public section
set_option linter.unusedVariables false
namespace GridCayley
universe u
section
attribute [local irreducible] Check.run Check.search
theorem reps_runs : ∀ p∈Check.reps, Check.run p.1 p.2=false := by
 intro p hp
 simp [Check.reps] at hp
 rcases hp with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst p
 · exact Check.case1_2
 · exact Check.case1_3
 · exact Check.case1_4
 · exact Check.case1_5
 · exact Check.case1_6
 · exact Check.case1_8
 · exact Check.case1_9
 · exact Check.case1_10
 · exact Check.case1_12
 · exact Check.case1_13
 · exact Check.case1_14
 · exact Check.case1_16
 · exact Check.case2_4
 · exact Check.case2_6
 · exact Check.case2_8
 · exact Check.case2_10
variable {Γ:Type u} [hGroup:AddCommGroup Γ] [hEq:DecidableEq Γ] [hFin:Fintype Γ]
theorem grid_five_exact_lower
 {S:Finset Γ} {f:Point→Γ} (E:Embeds 5 S f) : 35≤Fintype.card Γ := by
 have hmin := degree_at_least_four E (center_inner (by decide : 5≤5))
 by_cases h4:S.card=4
 · exact degree_four_lower E (by decide) h4
 by_cases h5:S.card=5
 · have h34 := grid_five_degree_five E h5
   by_contra hn
   have he : Fintype.card Γ=34 := by omega
   obtain ⟨e⟩ := cyclic34 he
   have E' := map_embedding E e
   have hd : (S.image e).card=5 := by rw [Finset.card_image_of_injective _ e.injective,h5]
   exact Check.no_embedding_reps reps_runs E' hd
 · exact grid_five_large_degree E (by omega)
end
/-- Full previously open range of Fokam Souop–Bitjoka, Problem 6, r ≥ 5.
The cases r=3,4 were already proved in the source. -/
theorem square_grid_minimum (r:ℕ) (hr:5≤r) :
 (∀ (Γ:Type u) [hGroup:AddCommGroup Γ] [hEq:DecidableEq Γ] [hFin:Fintype Γ]
   (S:Finset Γ) (f:Point→Γ), Embeds r S f → r*(r+2)≤Fintype.card Γ) ∧
 (∃ (S:Finset (ZMod (r*(r+2)))) (f:Point→ZMod (r*(r+2))), Embeds r S f) := by
 constructor
 · intro Γ hGroup hEq hFin S f E
   by_cases h5:r=5
   · subst r
     exact grid_five_exact_lower E
   · exact large_grid_lower E (by omega)
 · exact ⟨upperSet r,upperMap r,upper_embedding r (by omega)⟩
#print axioms square_grid_minimum
end GridCayley
