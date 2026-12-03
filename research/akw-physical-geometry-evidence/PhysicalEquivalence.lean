import FullPencil
import MatchEigen
import OrbitPhysical
open Finset Matrix
open scoped BigOperators ComplexConjugate ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace HildebrandPhysical

def unsortedPairs (m : ℕ) : AKW.PosSlot m ⊕ AKW.Pair m ≃ Fin m × Fin m where
  toFun
    | .inl (.inl i) => (i,i)
    | .inl (.inr e) => e.1
    | .inr e => e.1.swap
  invFun p := if h : p.1 < p.2 then .inl (.inr ⟨p,h⟩)
    else if e : p.1=p.2 then .inl (.inl p.1)
    else .inr ⟨p.swap,by change p.2 < p.1; exact lt_of_le_of_ne (le_of_not_gt h) (Ne.symm e)⟩
  left_inv := by
    rintro ((i|⟨⟨i,j⟩,h⟩)|⟨⟨i,j⟩,h⟩)
    · simp
    · simp [h]
    · simp [h,not_lt.mpr h.le,Ne.symm h.ne]
  right_inv := by
    rintro ⟨i,j⟩
    rcases lt_trichotomy i j with h|h|h
    · simp [h]
    · subst j; simp
    · simp [not_lt.mpr h.le,Ne.symm h.ne]

def slotEquiv (m k : ℕ) : AKW.Uslot m k ≃ (Fin m×Fin m) ⊕ Fin k :=
  (Equiv.sumAssoc (AKW.PosSlot m) (AKW.Pair m) (Fin k)).symm.trans
    (Equiv.sumCongr (unsortedPairs m) (Equiv.refl _))

theorem slot_weight {m k : ℕ} (v : Fin m → ℝ) (e : AKW.Uslot m k) :
    rawSlots v (slotEquiv m k e) = AKW.qslot v e := by
  rcases e with (i|⟨⟨i,j⟩,h⟩)|(⟨⟨i,j⟩,h⟩|z)
  · simp [slotEquiv,unsortedPairs,rawSlots,pairWeight,AKW.qslot,AKW.qpos,pow_two]
  · simp [slotEquiv,unsortedPairs,rawSlots,pairWeight,AKW.qslot,AKW.qpos,h.le]
  · simp [slotEquiv,unsortedPairs,rawSlots,pairWeight,AKW.qslot,not_le.mpr h,mul_comm]
  · simp [slotEquiv,unsortedPairs,rawSlots,AKW.qslot]

/-- The physical APPT definition (every global unitary, actual complex bipartite matrices,
actual partial transpose, ordinary positive semidefiniteness) is equivalent to the full
real signed-Schmidt permutation criterion, without additional bridge hypotheses. -/
theorem physicalAPPT_iff_permAPPT {m n : ℕ} (hd : m≤n)
    (x : Fin m × Fin n → ℝ) :
    physicalAPPT x ↔ AKW.permAPPT (m:=m) (k:=m*(n-m)) x := by
  rw [physical_iff_all_pure_orbits]
  constructor
  · intro h σ v
    obtain ⟨B,e,he⟩ := realize_eigenvalues hd v
    let θ := (slotEquiv m (m*(n-m))).trans e
    have hv (a) : (pure_pt_hermitian B).eigenvalues (θ a) = AKW.qslot v a :=
      (he _).trans (slot_weight v a)
    have hh := h B (θ.symm.trans σ)
    rw [← θ.sum_comp] at hh
    simpa only [Equiv.trans_apply,Equiv.symm_apply_apply,hv] using hh
  · intro h B σ
    obtain ⟨v,_,e,he⟩ := pure_eigenvalues hd B
    let θ := (slotEquiv m (m*(n-m))).trans e
    have hv (a) : (pure_pt_hermitian B).eigenvalues (θ a) = AKW.qslot v a :=
      (he _).trans (slot_weight v a)
    rw [← θ.sum_comp]
    simpa only [Equiv.trans_apply,hv] using (h (θ.trans σ) v)

theorem physicalAPPT_iff_all_Hildebrand_pencils_psd {m n : ℕ} (hd : m≤n)
    (x : Fin m × Fin n → ℝ) :
    physicalAPPT x ↔ ∀ σ : AKW.Uslot m (m*(n-m)) ≃ (Fin m×Fin n),
       (AKW.pencil x σ).PosSemidef :=
  (physicalAPPT_iff_permAPPT hd x).trans (AKW.permAPPT_iff_psd x)

#print axioms physicalAPPT_iff_permAPPT
#print axioms physicalAPPT_iff_all_Hildebrand_pencils_psd
end HildebrandPhysical
end
