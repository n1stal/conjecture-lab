import OrderedPhysical
import SortingClassification
namespace HildebrandPhysical
noncomputable section
open AKW

/-- Probability spectrum whose *every* global unitary orbit member has positive partial
transpose. The order of the basis labels is immaterial; spectral sorting below refers
to the usual order on the explicit list of m n eigenvalues. -/
def densityAPPTspectra (m n : ℕ) : Set (Fin (m*n) → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ mass x = 1 ∧ physicalAPPT (fun j => x (finProdFinEquiv j))}

theorem densityAPPT_eq_pencils {m n : ℕ} (hd : m ≤ n) :
    densityAPPTspectra m n = unorderedPencilSet (m:=m) (k:=m*(n-m)) (Fin (m*n)) := by
  ext x
  change ((∀ i, 0 ≤ x i) ∧ mass x = 1 ∧ physicalAPPT (fun j => x (finProdFinEquiv j))) ↔ _
  rw [physicalAPPT_iff_permAPPT hd, permAPPT_congr]
  rfl

private theorem card_ge_two {m n : ℕ} (hm : 2 ≤ m) (hd : m ≤ n) : 2 ≤ m*n :=
  calc 2 ≤ m := hm
       _ = m*1 := by simp
       _ ≤ m*n := Nat.mul_le_mul_left m (by omega)

private theorem nontrivial_fin {q : ℕ} (hq : 2 ≤ q) : Nontrivial (Fin q) :=
  ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun he => by
    have hh := congrArg Fin.val he
    exact (by decide : (0 : ℕ) ≠ 1) hh⟩⟩

/-- For actual m-by-n absolutely PPT density spectra, the sole additional extreme
point introduced by sorting is the maximally mixed spectrum (AKW Section 5.1). -/
theorem physicalAKW_sorting_extreme_classification {m n : ℕ} (hm : 2 ≤ m) (hd : m ≤ n) :
    ((densityAPPTspectra m n) ∩ {x | Antitone x}).extremePoints ℝ =
      {uniform (Fin (m*n))} ∪ ((densityAPPTspectra m n).extremePoints ℝ ∩ {x | Antitone x}) := by
  have := nontrivial_fin (card_ge_two hm hd)
  rw [densityAPPT_eq_pencils hd]
  let idx : Uslot m (m*(n-m)) ≃ Fin (m*n) :=
    ((blockMap (Fintype.equivFin (Pair m)) (Fintype.equivFin (PosSlot m))).trans
      (rectCoords m n hd).symm).trans finProdFinEquiv
  exact sorted_extreme_classification hm _ idx

theorem physicalAKW_mixed_not_unrestricted_extreme {m n : ℕ} (hm : 2 ≤ m) (hd : m ≤ n) :
    uniform (Fin (m*n)) ∉ (densityAPPTspectra m n).extremePoints ℝ := by
  have := nontrivial_fin (card_ge_two hm hd)
  rw [densityAPPT_eq_pencils hd]
  exact uniform_not_unrestricted_extreme _

#print axioms physicalAKW_sorting_extreme_classification
#print axioms physicalAKW_mixed_not_unrestricted_extreme
end
end HildebrandPhysical
