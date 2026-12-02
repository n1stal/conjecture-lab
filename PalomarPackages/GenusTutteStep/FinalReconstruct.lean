module
public import FinalReconstructAux
public import AnchorReconstruction
public import GenusQuantitative
@[expose] public section
namespace GenusTutteStep
open Classical Finset Matroid
noncomputable section
set_option linter.unusedSectionVars false

theorem reconstruction_genus_bound {E E':Type*} [_hF:Fintype E] [_hD:DecidableEq E] [_hF':Fintype E'] [_hD':DecidableEq E']
    (M:Matroid E)(N:Matroid E')(hM:M.E=Set.univ)(hN:N.E=Set.univ)
    (he:genusTutte M (reconGenus (min (coreClasses M).card (coreClasses M✶).card))=
       genusTutte N (reconGenus (min (coreClasses M).card (coreClasses M✶).card))) :
    ∃ e:E≃E',M.mapEquiv e=N := by
  apply reconstruct_from_smaller_side M N hM hN ?_ ?_ he
  · exact reconstruct_small_classes M N hM hN
  · exact reconstruct_small_classes M✶ N✶ (by simpa) (by simpa)

/-- A uniform little-oh upper bound, over all finite full-ground matroids, on the genus
    of the source Tutte polynomial sufficient to identify a matroid up to isomorphism. -/
theorem miezaki_problem_5_8 :
    ∀ ε:ℝ,0<ε→∃ B:ℕ,∀ n:ℕ,∀ M:Matroid (Fin n),M.E=Set.univ→B≤baseCount M→
      ∃ g:ℕ,0<g∧(g:ℝ)≤ε*baseCount M∧
        ∀ n':ℕ,∀ N:Matroid (Fin n'),N.E=Set.univ→genusTutte M g=genusTutte N g→
          ∃ e:Fin n≃Fin n',M.mapEquiv e=N := by
  intro ε hε
  obtain ⟨B,hB⟩:=reconstruct_genus_uniform_bound ε hε
  refine ⟨B,?_⟩
  intro n M hM hb
  refine ⟨reconGenus (min (coreClasses M).card (coreClasses M✶).card),reconGenus_pos _,hB n M hM hb,?_⟩
  intro n' N hN he
  exact reconstruction_genus_bound M N hM hN he

/-- Explicit sublinear reconstruction genus bound, valid without asymptotic qualifications. -/
theorem miezaki_reconstruction_quantitative {n:ℕ}(M:Matroid (Fin n))(hM:M.E=Set.univ):
    ∃ g:ℕ,0<g∧g≤4*(Nat.sqrt (baseCount M)+1)*(Nat.log2 (baseCount M+1)+5)∧
      ∀ n':ℕ,∀ N:Matroid (Fin n'),N.E=Set.univ→genusTutte M g=genusTutte N g→
        ∃ e:Fin n≃Fin n',M.mapEquiv e=N := by
  refine ⟨reconGenus (min (coreClasses M).card (coreClasses M✶).card),reconGenus_pos _,
    reconGenus_log_bound _ _ (basis_count_bound M hM),?_⟩
  intro n' N hN he
  exact reconstruction_genus_bound M N hM hN he

#print axioms miezaki_reconstruction_quantitative
#print axioms reconstruction_genus_bound
#print axioms miezaki_problem_5_8
end
end GenusTutteStep
