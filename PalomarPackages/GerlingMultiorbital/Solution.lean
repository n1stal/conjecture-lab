module
public import GerlingFinal
public import GerlingNoniso
@[expose] public section
namespace Gerling

/-- There are nonisomorphic simple graphs with the same faithful C2 action
whose multiorbital bivariate polynomials agree identically but whose
ordinary orbital bivariate polynomials differ. -/
theorem gerling_multiorbital_converse_false :
    ∃ (G H:Graph 8)(τ:Equiv.Perm (Fin 8)),
      (∀ i,G i i=false) ∧ (∀i,H i i=false) ∧
      (∀i j,G i j=G j i) ∧ (∀i j,H i j=H j i) ∧
      Function.Involutive τ ∧ τ≠Equiv.refl (Fin 8) ∧
      (∀i j,G (τ i) (τ j)=G i j) ∧ (∀i j,H (τ i) (τ j)=H i j) ∧
      (¬∃ e:Equiv.Perm (Fin 8),∀i j,G i j=H (e i) (e j)) ∧
      (∀y z,multiTwice G τ y z=multiTwice H τ y z) ∧
      orbitalTwice G τ 1 1≠orbitalTwice H τ 1 1 :=
  ⟨graphA,graphB,swap01,graphA_simple,graphB_simple,graphA_sym,graphB_sym,
    swap01_involutive,swap01_nontrivial,graphA_autom,graphB_autom,graph_noniso,
    graph_multi_eq,graph_orbital_ne⟩

#print axioms gerling_multiorbital_converse_false
end Gerling
