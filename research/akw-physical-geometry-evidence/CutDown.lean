import FullPencil
import Mathlib.Logic.Equiv.Fintype
open Finset
open scoped BigOperators
open AKW
noncomputable section
set_option linter.unusedSimpArgs false
namespace HildebrandPhysical

/-- Extend all assignments on the common image to a bijection of two equal-size blocks. -/
theorem extend_on_overlap {S H I : Type*} [Fintype S] [Fintype H] (eqv : S ≃ H)
    (g : S → I) (hin : Function.Injective g) (h : H → I) (hjn : Function.Injective h) :
    ∃ e : S ≃ H, ∀ s t, g s = h t → e s = t := by
  classical
  let T := {p : S × H // g p.1 = h p.2}
  let f : T → H := fun p => eqv p.1.1
  let j : T → H := fun p => p.1.2
  have hf : Function.Injective f := by
    intro a b hab; have h1 := eqv.injective hab
    exact Subtype.ext (Prod.ext h1 (hjn (a.2.symm.trans ((congrArg g h1).trans b.2))))
  have hj : Function.Injective j := by
    intro a b hab
    exact Subtype.ext (Prod.ext (hin (a.2.trans ((congrArg h hab).trans b.2.symm))) hab)
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair f j hf hj
  exact ⟨eqv.trans π, fun s t he => hπ ⟨(s,t),he⟩⟩

def signAction {m k : ℕ} (v : Fin m → ℝ) : Uslot m k → Uslot m k
  | .inl (.inl i) => .inl (.inl i)
  | .inl (.inr e) => if v e.1.1 * v e.1.2 < 0 then .inr (.inl e) else .inl (.inr e)
  | .inr (.inl e) => if v e.1.1 * v e.1.2 < 0 then .inl (.inr e) else .inr (.inl e)
  | .inr (.inr z) => .inr (.inr z)

def signSlots {m k : ℕ} (v : Fin m → ℝ) : Equiv.Perm (Uslot m k) :=
  (show Function.Involutive (signAction (k:=k) v) by
    rintro ((i|e)|(e|z))
    · rfl
    · by_cases h : v e.1.1 * v e.1.2 < 0 <;> simp [signAction,h]
    · by_cases h : v e.1.1 * v e.1.2 < 0 <;> simp [signAction,h]
    · rfl).toPerm

theorem qslot_signSlots {m k : ℕ} (v : Fin m → ℝ) (w : Uslot m k) :
    qslot v (signSlots v w) = qslot (fun i => |v i|) w := by
  change qslot v (signAction v w) = _
  rcases w with (i|e)|(e|z)
  · simp [signAction,qslot,qpos,←abs_mul,abs_of_nonneg (mul_self_nonneg (v i))]
  · by_cases h : v e.1.1 * v e.1.2 < 0 <;>
      simp [signAction,qslot,qpos,h,←abs_mul,abs_of_neg,abs_of_nonneg]; exact (abs_of_nonneg (le_of_not_gt h)).symm
  · by_cases h : v e.1.1 * v e.1.2 < 0 <;>
      simp [signAction,qslot,qpos,h,←abs_mul,abs_of_neg,abs_of_nonneg]; exact (abs_of_nonneg (le_of_not_gt h)).symm
  · rfl

theorem permAPPT_iff_nonnegative {m k : ℕ} {I : Type*} (x : I → ℝ) :
    permAPPT (m:=m) (k:=k) x ↔
      ∀ (σ : Uslot m k ≃ I) (v : Fin m → ℝ), (∀ i, 0 ≤ v i) →
         0 ≤ ∑ s, x (σ s) * qslot v s := by
  constructor
  · exact fun h σ v _ => h σ v
  · intro h σ v
    rw [← Equiv.sum_comp (signSlots v)]
    simpa only [Equiv.trans_apply,qslot_signSlots] using
      h ((signSlots v).trans σ) (fun i => |v i|) (fun i => abs_nonneg _)

abbrev Split (m k : ℕ) := HT m ⊕ Fin k
def headLabel {m k : ℕ} (i : Head m) : Split m k := .inl (.inl i)
def tailLabel {m k : ℕ} (i : Tail m) : Split m k := .inl (.inr i)
def negLabel {m k : ℕ} (i : Pair m) : Uslot m k := .inr (.inl i)
def posLabel {m k : ℕ} (i : PosSlot m) : Uslot m k := .inl i

def blockMap {m k : ℕ} (n : Pair m ≃ Head m) (p : PosSlot m ≃ Tail m) :
    Uslot m k ≃ Split m k where
  toFun
    | .inl i => .inl (.inr (p i))
    | .inr (.inl j) => .inl (.inl (n j))
    | .inr (.inr z) => .inr z
  invFun
    | .inl (.inl j) => .inr (.inl (n.symm j))
    | .inl (.inr i) => .inl (p.symm i)
    | .inr z => .inr (.inr z)
  left_inv := by rintro (i|(j|z)) <;> simp
  right_inv := by rintro ((j|i)|z) <;> simp

theorem sum_block {m k : ℕ} {I : Type*} (x : I → ℝ) (σ : Uslot m k → I) (v : Fin m → ℝ) :
    ∑ s, x (σ s) * qslot v s =
      (∑ i : PosSlot m, x (σ (posLabel i)) * qpos v i) -
      ∑ j : Pair m, x (σ (negLabel j)) * (v j.1.1 * v j.1.2) := by
  simp [Fintype.sum_sum_type, qslot, posLabel, negLabel, sub_eq_add_neg]

theorem qpos_nonneg {m : ℕ} {v : Fin m → ℝ} (hv : ∀ i, 0 ≤ v i) (j : PosSlot m) :
    0 ≤ qpos v j := by rcases j with i|e <;> exact mul_nonneg (hv _) (hv _)

/-- The sharp cut-down rearrangement, independent of sorting within blocks.  The middle
slots can be ignored exactly, including zero or repeated Schmidt coefficients. -/
theorem full_iff_cut {m k : ℕ} (x : Split m k → ℝ)
    (hht : ∀ (s : Head m) (t : Tail m), x (tailLabel t) ≤ x (headLabel s))
    (hhm : ∀ (s : Head m) (z : Fin k), x (.inr z) ≤ x (headLabel s))
    (hmt : ∀ (z : Fin k) (t : Tail m), x (tailLabel t) ≤ x (.inr z)) :
    permAPPT (m:=m) (k:=k) x ↔ orderedHildebrand (core x) := by
  rw [permAPPT_iff_nonnegative]
  constructor
  · intro hp v hv neg pos
    have hh := hp (blockMap neg pos) v hv
    rw [sum_block] at hh
    exact sub_nonneg.mp hh
  · intro hp σ v hv
    obtain ⟨en,hen⟩ := extend_on_overlap (Fintype.equivFin (Pair m))
      (fun j => σ (negLabel j)) (σ.injective.comp (Sum.inr_injective.comp Sum.inl_injective))
      (headLabel (k:=k)) (Sum.inl_injective.comp Sum.inl_injective)
    obtain ⟨ep,hep⟩ := extend_on_overlap (Fintype.equivFin (PosSlot m))
      (fun i => σ (posLabel i)) (σ.injective.comp Sum.inl_injective)
      (tailLabel (k:=k)) (Sum.inl_injective.comp Sum.inr_injective)
    have hneg (j : Pair m) : x (σ (negLabel j)) ≤ x (headLabel (en j)) := by
      cases h : σ (negLabel j) with
      | inl a => cases a with
                 | inl u => rw [hen j u h]; exact le_rfl
                 | inr u => exact hht _ _
      | inr u => exact hhm _ _
    have hpos (i : PosSlot m) : x (tailLabel (ep i)) ≤ x (σ (posLabel i)) := by
      cases h : σ (posLabel i) with
      | inl a => cases a with
                 | inl u => exact hht _ _
                 | inr u => rw [hep i u h]; exact le_rfl
      | inr u => exact hmt _ _
    rw [sum_block,sub_nonneg]
    calc
      _ ≤ ∑ j : Pair m, x (headLabel (en j)) * (v j.1.1 * v j.1.2) :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hneg j) (mul_nonneg (hv _) (hv _))
      _ ≤ ∑ i : PosSlot m, x (tailLabel (ep i)) * qpos v i := hp v hv en ep
      _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hpos i) (qpos_nonneg hv i)

end HildebrandPhysical
end


