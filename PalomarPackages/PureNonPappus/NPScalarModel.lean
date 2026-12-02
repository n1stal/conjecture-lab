module
public import NPScalarImpossible
public import NPBad
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
@[expose] public section
namespace PureMulti
open Matrix
variable {K : Type*} [Field K]

theorem bracket_ne_zero_iff (a b c : Fin 3 → K) :
    bracket a b c ≠ 0 ↔ LinearIndependent K ![a,b,c] := by
  let A : Matrix (Fin 3) (Fin 3) K := Matrix.of ![a,b,c]
  change A.det ≠ 0 ↔ LinearIndependent K (fun i => A i)
  rw [← Matrix.det_transpose]
  constructor
  · exact Matrix.linearIndependent_cols_of_det_ne_zero
  · intro h hz
    obtain ⟨d,hd,hde⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
    have hi : Function.Injective A.transpose.mulVec := Matrix.mulVec_injective_iff.mpr h
    apply hd
    apply hi
    simpa using hde

theorem triple_range (i j k : Fin 9) :
    Set.range (![i,j,k] : Fin 3 → Fin 9) = (↑({i,j,k}:Finset (Fin 9)) : Set (Fin 9)) := by
  ext x
  simp only [Set.mem_range, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨r,rfl⟩
    fin_cases r <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩

theorem triple_inj (i j k : Fin 9) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    Function.Injective (![i,j,k] : Fin 3 → Fin 9) := by
  intro p q h
  fin_cases p <;> fin_cases q <;> simp_all

theorem bracket_iff_indep (a : Fin 9 → Fin 3 → K) (i j k : Fin 9)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    bracket (a i) (a j) (a k) ≠ 0 ↔
      LinearIndepOn K a (↑({i,j,k}:Finset (Fin 9)) : Set (Fin 9)) := by
  rw [bracket_ne_zero_iff, ← triple_range]
  rw [linearIndepOn_range_iff (triple_inj i j k hij hik hjk)]
  have he : (![a i,a j,a k] : Fin 3 → Fin 3 → K) = a ∘ ![i,j,k] := by
    funext r; fin_cases r <;> rfl
  rw [he]

/-- No scalar representation of the rank-three non-Pappus matroid over any field. -/
theorem nonpappus_no_scalar (a : Fin 9 → Fin 3 → K)
    (h : ∀ s:Finset (Fin 9), s.card=3 →
      (LinearIndepOn K a (↑s:Set (Fin 9)) ↔ ¬ npBad s)) : False := by
  have hdet : ∀ i j k : Fin 9, i≠j → i≠k → j≠k →
      (bracket (a i) (a j) (a k) ≠ 0 ↔ ¬ npBad {i,j,k}) := by
    intro i j k hij hik hjk
    rw [bracket_iff_indep a i j k hij hik hjk]
    apply h
    simp [hij,hik,hjk]
  have hgood : ∀ i : Fin 9, i ≠ 0 → i ≠ 3 → bracket (a 0) (a i) (a 3) ≠ 0 := by
    intro i hi hj
    apply (hdet 0 i 3 (Ne.symm hi) (by decide) hj).mpr
    fin_cases i <;> first | contradiction | (unfold npBad npBadSets; decide)
  have hz : ∀ i j k : Fin 9, i≠j → i≠k → j≠k → npBad {i,j,k} →
      bracket (a i) (a j) (a k) = 0 := by
    intro i j k hij hik hjk hb
    by_contra hn
    exact ((hdet i j k hij hik hjk).mp hn) hb
  exact (hdet 6 7 8 (by decide) (by decide) (by decide)).mpr (by unfold npBad npBadSets; decide)
    (pappus_incidence hgood
      (hz 0 1 2 (by decide) (by decide) (by decide) (by unfold npBad npBadSets; decide))
      (hz 3 4 5 (by decide) (by decide) (by decide) (by unfold npBad npBadSets; decide))
      (hz 0 4 6 (by decide) (by decide) (by decide) (by unfold npBad npBadSets; decide))
      (hz 1 3 6 (by decide) (by decide) (by decide) (by unfold npBad npBadSets; decide))
      (hz 0 5 7 (by decide) (by decide) (by decide) (by unfold npBad npBadSets; decide))
      (hz 2 3 7 (by decide) (by decide) (by decide) (by unfold npBad npBadSets; decide))
      (hz 1 5 8 (by decide) (by decide) (by decide) (by unfold npBad npBadSets; decide))
      (hz 2 4 8 (by decide) (by decide) (by decide) (by unfold npBad npBadSets; decide)))

#print axioms nonpappus_no_scalar
end PureMulti
