module

public import BorgProof.BorgSignedBinary
public import Mathlib.Data.ZMod.Defs

@[expose] public section

/-! Literal finite arbitrary k-signed systems, including both original
2007 Conjecture 1.4 and the iff statement (2009 Conjecture 6.1). -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace BorgSigned
open Product Model Energy Strict Binary

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- All finite base families; no compression or heredity premise. The
strict-structure assertion is for a nonempty signed system, as usual. -/
theorem borg_signed_2007_2009 (k : ℕ) [NeZero k] (hk : 2≤k) (F : Base α) :
    (∀ I : Family α (ZMod k), I⊆signed F → Intersecting I →
      I.card≤largestStar (κ:=ZMod k) F) ∧
    (0<largestStar (κ:=ZMod k) F →
      (∃ i : α, (star F i (0:ZMod k)).card=largestStar (κ:=ZMod k) F) ∧
      ((¬StrictEKR (κ:=ZMod k) F) ↔
        (k=2 ∧ ∃ i j l : α, i≠j ∧ i≠l ∧ j≠l ∧
          sameIncidence F i j ∧ sameIncidence F i l ∧
          (star F i (0:ZMod k)).card=largestStar (κ:=ZMod k) F))) := by
  have hq : (2:ℚ)≤q (ZMod k) := by unfold q; rw [ZMod.card]; exact_mod_cast hk
  refine ⟨fun I hsub hI => signed_card_le hq hsub hI,?_⟩
  intro hM
  refine ⟨largest_attained F hM,?_⟩
  rw [strict_iff_not_exceptional hq F hM,not_not]
  unfold Exceptional
  rw [ZMod.card]
  simp [hM]

#print axioms BorgSigned.borg_signed_2007_2009
#print axioms BorgSigned.Energy.signed_card_le
#print axioms BorgSigned.Strict.maximum_is_star
#print axioms BorgSigned.Binary.exceptional_witness

end BorgSigned
