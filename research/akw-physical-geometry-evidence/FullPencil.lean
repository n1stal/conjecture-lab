import OrderedHildebrand
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

set_option autoImplicit false
namespace AKW
noncomputable section
open scoped BigOperators Matrix
open Matrix

/-- All m² + k Schmidt slots, including labelled zero slots for k=m(n−m). -/
abbrev Uslot (m k : ℕ) := PosSlot m ⊕ (Pair m ⊕ Fin k)
def qslot {m k : ℕ} (v : Fin m → ℝ) : Uslot m k → ℝ :=
  Sum.elim (qpos v) (Sum.elim (fun ij => -(v ij.1.1 * v ij.1.2)) (fun _ => 0))

/-- A literal spectral test in terms of the signed Schmidt products and all assignments. -/
def permAPPT {m k : ℕ} {I : Type*} (x : I → ℝ) : Prop :=
  ∀ (σ : Uslot m k ≃ I) (v : Fin m → ℝ), 0 ≤ ∑ s, x (σ s) * qslot v s

def unorderedPencilSet {m k : ℕ} (I : Type*) [Fintype I] : Set (I → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ mass x = 1 ∧ permAPPT (m := m) (k := k) x}

def edgeM {m : ℕ} (e : Pair m) : Matrix (Fin m) (Fin m) ℝ :=
  single e.1.1 e.1.2 (1/2) + single e.1.2 e.1.1 (1/2)

def slotM {m k : ℕ} : Uslot m k → Matrix (Fin m) (Fin m) ℝ :=
  Sum.elim (Sum.elim (fun i => single i i 1) edgeM) (Sum.elim (fun e => -edgeM e) (fun _ => 0))

def pencil {m k : ℕ} {I : Type*} (x : I → ℝ) (σ : Uslot m k ≃ I) :
    Matrix (Fin m) (Fin m) ℝ := ∑ s, x (σ s) • slotM s

theorem slot_hermitian {m k} (s : Uslot m k) : (slotM s).IsHermitian := by
  rcases s with (i|e)|(e|z)
  · change (single i i (1 : ℝ)).IsHermitian; simp [IsHermitian]
  · change (edgeM e).IsHermitian; simp [IsHermitian, edgeM, add_comm]
  · change (-edgeM e).IsHermitian; simp [IsHermitian, edgeM, add_comm]
  · exact isHermitian_zero

theorem pencil_hermitian {m k} {I : Type*} (x : I → ℝ) (σ : Uslot m k ≃ I) :
    (pencil x σ).IsHermitian := by
  simp only [pencil, IsHermitian, conjTranspose_sum, conjTranspose_smul, star_trivial,
    (slot_hermitian _).eq]

/-- Quadratic evaluation of a symmetric elementary pencil. -/
theorem qslot_eq {m k} (s : Uslot m k) (v : Fin m → ℝ) :
    v ⬝ᵥ (slotM s *ᵥ v) = qslot v s := by
  rcases s with (i|e)|(e|z)
  · simp [slotM, qslot, qpos, single_mulVec_eq, dotProduct_smul]
  · simp [slotM, qslot, qpos, edgeM, add_mulVec, dotProduct_add,
      single_mulVec_eq, dotProduct_smul]; ring
  · simp [slotM, qslot, edgeM, neg_mulVec, add_mulVec, dotProduct_neg, dotProduct_add,
      single_mulVec_eq, dotProduct_smul]; ring
  · simp [slotM, qslot]

theorem pencil_eval {m k} {I : Type*} (x : I → ℝ) (σ : Uslot m k ≃ I) (v : Fin m → ℝ) :
    v ⬝ᵥ (pencil x σ *ᵥ v) = ∑ s, x (σ s) * qslot v s := by
  simp only [pencil, sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul,
    qslot_eq, smul_eq_mul]

theorem permAPPT_iff_psd {m k} {I : Type*} (x : I → ℝ) :
    permAPPT (m := m) (k := k) x ↔ ∀ σ : Uslot m k ≃ I, (pencil x σ).PosSemidef := by
  constructor
  · intro h σ; refine PosSemidef.of_dotProduct_mulVec_nonneg (pencil_hermitian x σ) ?_
    intro v; simpa only [star_trivial, pencil_eval] using h σ v
  · intro h σ v
    simpa only [star_trivial, pencil_eval] using (h σ).dotProduct_mulVec_nonneg v

end
end AKW
