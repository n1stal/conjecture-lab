module

public import PancakeOperator
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.Linarith

@[expose] public section

-- These six options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Pancake
open scoped BigOperators ComplexConjugate
open Finset Complex
noncomputable section
variable {m n : ℕ} [modelNZ : NeZero m]

def posInner (u v : Equiv.Perm (Fin n) → ℂ) : ℂ :=
  ∑ p, conj (u p) * v p

def deckInner (f g : Deck m n → ℂ) : ℂ :=
  ∑ p : Equiv.Perm (Fin n), ∑ c : Fin n → ZMod m, conj (f ⟨p,c⟩) * g ⟨p,c⟩

def posEnergy (r : Fin n → ZMod m) (u : Equiv.Perm (Fin n) → ℂ) : ℝ :=
  (posInner u (sectorLap r u)).re

def posNorm (u : Equiv.Perm (Fin n) → ℂ) : ℝ := (posInner u u).re

def deckEnergy (f : Deck m n → ℂ) : ℝ := (deckInner f (lap f)).re

def deckNorm (f : Deck m n → ℂ) : ℝ := (deckInner f f).re

def deckMean (f : Deck m n → ℂ) : ℂ :=
  ∑ p : Equiv.Perm (Fin n), ∑ c : Fin n → ZMod m, f ⟨p,c⟩

theorem deckInner_lift (r s : Fin n → ZMod m) (u v : Equiv.Perm (Fin n) → ℂ) :
    deckInner (lift r u) (lift s v) =
      if s=r then (m:ℂ)^n * posInner u v else 0 := by
  classical
  unfold deckInner lift posInner
  simp only [map_mul, ← phase_neg]
  have h (p : Equiv.Perm (Fin n)) (c : Fin n → ZMod m) :
      (phase r (-c) * conj (u p)) * (phase s c * v p) =
      phase (s-r) c * (conj (u p) * v p) := by
    rw [← phase_pair]
    ring
  simp_rw [h, ← sum_mul, sum_phase_charge]
  by_cases he : s=r
  · subst s
    simp
    rw [mul_sum]
  · simp [sub_ne_zero.mpr he,he]

theorem deckInner_sum_left {I : Type*} [Fintype I] (f : I → Deck m n → ℂ)
    (g : Deck m n → ℂ) :
    deckInner (fun x => ∑ i, f i x) g = ∑ i, deckInner (f i) g := by
  unfold deckInner
  simp_rw [map_sum, sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  rw [sum_comm]

theorem deckInner_sum_right {I : Type*} [Fintype I] (f : Deck m n → ℂ)
    (g : I → Deck m n → ℂ) :
    deckInner f (fun x => ∑ i, g i x) = ∑ i, deckInner f (g i) := by
  unfold deckInner
  simp_rw [mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  rw [sum_comm]

theorem deckInner_fourier (f g : Deck m n → ℂ) :
    deckInner f g = (m:ℂ)^n * ∑ r : Fin n → ZMod m,
      posInner (deckCoeff f r) (deckCoeff g r) := by
  classical
  have hf : f = fun t => ∑ r : Fin n → ZMod m, lift r (deckCoeff f r) t :=
    funext (fun t => (deckFourierExpansion f t).symm)
  have hg : g = fun t => ∑ r : Fin n → ZMod m, lift r (deckCoeff g r) t :=
    funext (fun t => (deckFourierExpansion g t).symm)
  conv_lhs => rw [hf,hg]
  rw [deckInner_sum_left]
  simp_rw [deckInner_sum_right, deckInner_lift, sum_ite_eq', mem_univ, ite_true, ← mul_sum]

theorem deckEnergy_fourier (f : Deck m n → ℂ) :
    deckEnergy f = (m:ℝ)^n * ∑ r : Fin n → ZMod m, posEnergy r (deckCoeff f r) := by
  unfold deckEnergy posEnergy
  rw [deckInner_fourier]
  simp_rw [show ∀ r : Fin n → ZMod m, deckCoeff (lap f) r = sectorLap r (deckCoeff f r) from
    fun r => funext (sectorCoeff_lap f r)]
  have h : (m:ℂ)^n = Complex.ofReal ((m:ℝ)^n) := by norm_cast
  rw [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  simp

theorem deckNorm_fourier (f : Deck m n → ℂ) :
    deckNorm f = (m:ℝ)^n * ∑ r : Fin n → ZMod m, posNorm (deckCoeff f r) := by
  unfold deckNorm posNorm
  rw [deckInner_fourier]
  have h : (m:ℂ)^n = Complex.ofReal ((m:ℝ)^n) := by norm_cast
  rw [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  simp

theorem deckMean_fourier (f : Deck m n → ℂ) :
    deckMean f = (m:ℂ)^n * ∑ p, deckCoeff f 0 p := by
  unfold deckMean deckCoeff fourier
  simp only [phase, Pi.zero_apply, zero_mul, sum_const_zero, root_zero, one_mul]
  simp_rw [← mul_sum]
  have h : (m:ℂ)^n ≠ 0 := pow_ne_zero _ (by exact_mod_cast (NeZero.ne m))
  rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]

/-- If all nonzero charge sectors obey the lower energy bound and the
zero sector obeys it on zero-mean vectors, the actual full graph obeys it. -/
theorem deck_bound_of_sector_bound (t : ℝ)
    (hall : ∀ (r : Fin n → ZMod m) (u : Equiv.Perm (Fin n) → ℂ),
      (r ≠ 0 ∨ ∑ p, u p = 0) → t * posNorm u ≤ posEnergy r u)
    (f : Deck m n → ℂ) (hf : deckMean f=0) :
    t*deckNorm f ≤ deckEnergy f := by
  rw [deckNorm_fourier, deckEnergy_fourier]
  have hz : ∑ p, deckCoeff f 0 p = 0 := by
    rw [deckMean_fourier] at hf
    exact (mul_eq_zero.mp hf).resolve_left (pow_ne_zero _ (by exact_mod_cast (NeZero.ne m)))
  have h0 : 0 ≤ (m:ℝ)^n := pow_nonneg (Nat.cast_nonneg _) _
  rw [← mul_assoc, mul_comm t ((m:ℝ)^n), mul_assoc, mul_sum]
  apply mul_le_mul_of_nonneg_left _ h0
  apply sum_le_sum
  intro r hr
  apply hall
  by_cases h : r=0
  · right
    rw [h]
    exact hz
  · exact Or.inl h

end
end Pancake
