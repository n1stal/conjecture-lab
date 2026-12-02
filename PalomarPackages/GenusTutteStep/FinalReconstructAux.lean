module
public import ProfileTransport
public import BasisCount
public import GenusAsymptotic
public import Mathlib.Combinatorics.Matroid.Map
@[expose] public section
namespace GenusTutteStep
open Classical Finset Matroid
noncomputable section
set_option linter.unusedSectionVars false
variable {E E':Type*} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']

theorem primal_map_of_dual (M:Matroid E)(N:Matroid E')(e:E≃E')
    (h:M✶.mapEquiv e=N✶) : M.mapEquiv e=N := by
  have h' : (M.mapEquiv e)✶=N✶ := by
    rw [Matroid.mapEquiv_eq_map,Matroid.map_dual,←Matroid.mapEquiv_eq_map]
    exact h
  exact Matroid.dual_inj.mp h'

theorem reconstruct_from_smaller_side
    (M:Matroid E)(N:Matroid E')(hM:M.E=Set.univ)(hN:N.E=Set.univ)
    (hPrim : genusTutte M (reconGenus (coreClasses M).card)=genusTutte N (reconGenus (coreClasses M).card) →
      ∃ e:E≃E',M.mapEquiv e=N)
    (hDual : genusTutte M✶ (reconGenus (coreClasses M✶).card)=genusTutte N✶ (reconGenus (coreClasses M✶).card) →
      ∃ e:E≃E',M✶.mapEquiv e=N✶)
    (he:genusTutte M (reconGenus (min (coreClasses M).card (coreClasses M✶).card))=
       genusTutte N (reconGenus (min (coreClasses M).card (coreClasses M✶).card))) :
    ∃ e:E≃E',M.mapEquiv e=N := by
  by_cases h:(coreClasses M).card≤(coreClasses M✶).card
  · rw [min_eq_left h] at he
    exact hPrim he
  · rw [min_eq_right (Nat.le_of_not_ge h)] at he
    obtain ⟨e,hd⟩:=hDual (genus_dual_eq M N hM hN (reconGenus_pos _) he)
    exact ⟨e,primal_map_of_dual M N e hd⟩

theorem reconstruct_genus_uniform_bound :
    ∀ ε:ℝ,0<ε→∃ B:ℕ,∀ n:ℕ,∀ M:Matroid (Fin n),
      M.E=Set.univ→B≤baseCount M→
      (reconGenus (min (coreClasses M).card (coreClasses M✶).card):ℝ)≤ε*baseCount M := by
  intro ε hε
  obtain ⟨B,hB⟩ := reconGenus_uniform_little_o ε hε
  exact ⟨B,fun _ M hM hMB=>hB _ _ hMB (basis_count_bound M hM)⟩

#print axioms reconstruct_from_smaller_side
#print axioms reconstruct_genus_uniform_bound
end
end GenusTutteStep
