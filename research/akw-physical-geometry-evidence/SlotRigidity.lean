import FullPencil
import Mathlib.Data.Set.Insert

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace AKW
noncomputable section
open scoped BigOperators Matrix
open Matrix

/-- Combinatorial support of a positive square or pair monomial. -/
def mark {m : ℕ} : PosSlot m → Set (Fin m) :=
  Sum.elim (fun i => {i,i}) (fun e => {e.1.1,e.1.2})

theorem mark_injective {m : ℕ} : Function.Injective (mark (m:=m)) := by
  intro a b h
  rcases a with i|e <;> rcases b with j|f
  · change ({i,i} : Set _) = {j,j} at h
    rcases Set.pair_eq_pair_iff.mp h with h|h <;> simp [h.1]
  · change ({i,i} : Set _) = {f.1.1,f.1.2} at h
    rcases Set.pair_eq_pair_iff.mp h with h|h
    · exact False.elim (f.2.ne (h.1.symm.trans h.2))
    · exact False.elim (f.2.ne (h.2.symm.trans h.1))
  · change ({e.1.1,e.1.2} : Set _) = {j,j} at h
    rcases Set.pair_eq_pair_iff.mp h with h|h <;> exact False.elim (e.2.ne (h.1.trans h.2.symm))
  · change ({e.1.1,e.1.2} : Set _) = {f.1.1,f.1.2} at h
    rcases Set.pair_eq_pair_iff.mp h with h|h
    · exact congrArg Sum.inr (Subtype.ext (Prod.ext h.1 h.2))
    · have h₁ := e.2; have h₂ := f.2
      rw [h.1,h.2] at h₁; exact False.elim (not_lt_of_ge h₂.le h₁)

def posM {m : ℕ} : PosSlot m → Matrix (Fin m) (Fin m) ℝ :=
  Sum.elim (fun i => single i i 1) edgeM

theorem posM_support {m : ℕ} (a : PosSlot m) (v : Fin m → ℝ) (h : qpos v a ≠ 0) :
    {j | (posM a *ᵥ v) j ≠ 0} = mark a := by
  ext j
  rcases a with i|e
  · have hi : v i ≠ 0 := by simpa [qpos] using h
    by_cases hij : j = i
    · subst j; simp [mark, posM, single_mulVec, Function.update_apply, hi]
    · simp [mark, posM, single_mulVec, Function.update_apply, hij, Ne.symm hij, hi]
  · have hv : v e.1.1 ≠ 0 ∧ v e.1.2 ≠ 0 := by simpa [qpos] using h
    have he := e.2.ne
    by_cases ha : j = e.1.1
    · subst j
      simp [posM, edgeM, add_mulVec, single_mulVec, Function.update_apply, mark, he, he.symm, hv]
    · by_cases hb : j = e.1.2
      · subst j
        simp [posM, edgeM, add_mulVec, single_mulVec, Function.update_apply, mark, he, he.symm, hv]
      · simp [posM, edgeM, add_mulVec, single_mulVec, Function.update_apply, mark,
          ha, Ne.symm ha, hb, Ne.symm hb]

/-- If a slot's quadratic value is nonzero, its action at v distinguishes its label
even when other entries of v vanish or have the opposite sign. -/
theorem nonzero_action_injective {m k : ℕ} {s t : Uslot m k} {v : Fin m → ℝ}
    (h : (slotM s *ᵥ v) = slotM t *ᵥ v) (hs : qslot v s ≠ 0) : s = t := by
  have hq : qslot v s = qslot v t := by rw [← qslot_eq, ← qslot_eq, h]
  have ht : qslot v t ≠ 0 := hq ▸ hs
  rcases s with a|(e|zz) <;> rcases t with b|(f|ww)
  · change posM a *ᵥ v = posM b *ᵥ v at h
    have hab : mark a = mark b := by
      rw [← posM_support a v hs, ← posM_support b v ht, h]
    exact congrArg Sum.inl (mark_injective hab)
  · change posM a *ᵥ v = (-posM (.inr f)) *ᵥ v at h
    have hf : qpos v (.inr f) ≠ 0 := by simpa [qslot,qpos] using ht
    have ha : mark a = mark (.inr f) := by
      rw [← posM_support a v hs, ← posM_support (.inr f) v hf, h, neg_mulVec]; ext j; simp
    have ha' := mark_injective ha
    subst a
    change v f.1.1 * v f.1.2 = -(v f.1.1 * v f.1.2) at hq
    exact False.elim (hf (by change v f.1.1 * v f.1.2 = 0; linarith))
  · exact False.elim (ht rfl)
  · change (-posM (.inr e)) *ᵥ v = posM b *ᵥ v at h
    have he : qpos v (.inr e) ≠ 0 := by simpa [qslot,qpos] using hs
    have hb : mark (.inr e) = mark b := by
      rw [← posM_support (.inr e) v he, ← posM_support b v ht, ← h, neg_mulVec]; ext j; simp
    have hb' := (mark_injective hb).symm
    subst b
    change -(v e.1.1 * v e.1.2) = v e.1.1 * v e.1.2 at hq
    exact False.elim (he (by change v e.1.1 * v e.1.2 = 0; linarith))
  · change (-posM (.inr e)) *ᵥ v = (-posM (.inr f)) *ᵥ v at h
    have he : qpos v (.inr e) ≠ 0 := by simpa [qslot,qpos] using hs
    have hf : qpos v (.inr f) ≠ 0 := by simpa [qslot,qpos] using ht
    have hab : mark (.inr e) = mark (.inr f) := by
      simp only [neg_mulVec,neg_inj] at h
      rw [← posM_support (.inr e) v he, ← posM_support (.inr f) v hf, h]
    have hef : e = f := Sum.inr.inj (mark_injective hab)
    subst f; rfl
  · exact False.elim (ht rfl)
  all_goals exact False.elim (hs rfl)

/-- A zero-valued slot with nonzero action has an opposite-sign partner of zero value
and precisely opposite action. -/
theorem zero_slot_partner {m k : ℕ} {s : Uslot m k} {v : Fin m → ℝ}
    (hz : qslot v s = 0) (hn : slotM s *ᵥ v ≠ 0) :
    ∃ t : Uslot m k, t ≠ s ∧ qslot v t = 0 ∧ slotM t *ᵥ v = -(slotM s *ᵥ v) := by
  rcases s with (i|e)|(e|z)
  · have hi : v i = 0 := by simpa [qslot,qpos] using hz
    exact False.elim (hn (by simp [slotM,single_mulVec_eq,hi]))
  · refine ⟨.inr (.inl e), by simp, ?_, ?_⟩
    · simpa [qslot,qpos] using hz
    · simp [slotM, neg_mulVec]
  · refine ⟨.inl (.inr e), by simp, ?_, ?_⟩
    · simpa [qslot,qpos] using hz
    · simp [slotM, neg_mulVec]
  · exact False.elim (hn (by simp [slotM]))

#print axioms nonzero_action_injective
#print axioms zero_slot_partner
end
end AKW
