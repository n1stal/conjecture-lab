module
public import NotIso
public import TutteEquality
@[expose] public section
namespace BoninTutte
open Matroid
/-- Counterexample to the open Tutte uniqueness question in the
Bonin--de Mier 2025/2026 cyclic-flats presentation. Both witnesses are
connected lattice path matroids, and the first has no mixed pair. -/
theorem bonin_de_mier_tutte_uniqueness_false :
    ∃ (P Q P' Q':Finset (Fin 10)) (M N:Matroid (Fin 10)),
      connectedPaths P Q ∧ connectedPaths P' Q' ∧ noMixed P Q ∧
      isPathMatroid P Q M ∧ isPathMatroid P' Q' N ∧
      tuttePolynomial M=tuttePolynomial N ∧ ¬isoRanks M N := by
  exact ⟨P0,Q0,P1,Q1,M0,M1,p0_connected,p1_connected,p0_nomixed,
    matroid0_path,matroid1_path,tutte_eq,noniso⟩
#print axioms bonin_de_mier_tutte_uniqueness_false
end BoninTutte
