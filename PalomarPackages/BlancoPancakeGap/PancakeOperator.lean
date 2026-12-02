module

public import PancakeFourier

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
variable {m n : ℕ} [NeZero m]

theorem root_re (x : ZMod m) : (root x).re = Real.cos (2 * Real.pi * x.val / m) := by
  unfold root
  rw [ZMod.toAddCircle_apply, AddCircle.toCircle_apply_mk, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re]
  congr 1
  ring

theorem root_average (x : ZMod m) : (root x + root (-x))/2 = ((root x).re : ℂ) := by
  rw [root_neg]
  apply Complex.ext <;> simp [Complex.div_re, Complex.div_im] <;> ring

/-- The normalized graph Laplacian, averaging the two color directions.
At m=2 the two directions coincide, hence each original edge has weight one.
At m>=3 it is exactly half the unnormalized Cayley Laplacian. -/
def lap (f : Deck m n → ℂ) (g : Deck m n) : ℂ :=
  ∑ k : Fin n, (f g - (f (g.flip k 1) + f (g.flip k (-1)))/2)

/-- Sum of charges in the reversed prefix. -/
def chargeSum (r : Fin n → ZMod m) (p : Equiv.Perm (Fin n)) (k : Fin n) : ZMod m :=
  ∑ i, if (p i).val ≤ k.val then r i else 0

/-- Actual Fourier-reduced operator, retaining the signed cosine coefficient. -/
def sectorLap (r : Fin n → ZMod m) (u : Equiv.Perm (Fin n) → ℂ)
    (p : Equiv.Perm (Fin n)) : ℂ :=
  ∑ k : Fin n, (u p - ((root (chargeSum r p k)).re : ℂ) * u (p.trans (reversePerm k)))

def lift (r : Fin n → ZMod m) (u : Equiv.Perm (Fin n) → ℂ) (g : Deck m n) : ℂ :=
  phase r g.color * u g.pos

theorem phase_flip (r : Fin n → ZMod m) (g : Deck m n) (k : Fin n) (e : ZMod m) :
    phase r (g.flip k e).color = phase r g.color * root (chargeSum r g.pos k * e) := by
  unfold phase chargeSum
  simp only [Deck.flip_color, mul_add, sum_add_distrib, root_add]
  congr 1
  congr 1
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro i hi
  split_ifs <;> simp [*]

theorem sector_intertwines (r : Fin n → ZMod m) (u : Equiv.Perm (Fin n) → ℂ) (g : Deck m n) :
    lap (lift r u) g = lift r (sectorLap r u) g := by
  unfold lap lift sectorLap
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [phase_flip, phase_flip, mul_one, mul_neg, mul_one]
  change phase r g.color * u g.pos -
      (phase r g.color * root (chargeSum r g.pos k) * u (g.pos.trans (reversePerm k)) +
       phase r g.color * root (-chargeSum r g.pos k) * u (g.pos.trans (reversePerm k)))/2 =
      phase r g.color * (u g.pos - ((root (chargeSum r g.pos k)).re : ℂ) *
        u (g.pos.trans (reversePerm k)))
  have h := root_average (chargeSum r g.pos k)
  calc
    _ = phase r g.color * (u g.pos - ((root (chargeSum r g.pos k) +
        root (-chargeSum r g.pos k))/2)*u (g.pos.trans (reversePerm k))) := by ring
    _ = _ := by rw [h]

/-- Fourier coefficient of the color function at a fixed permutation. -/
def deckCoeff (f : Deck m n → ℂ) (r : Fin n → ZMod m) (p : Equiv.Perm (Fin n)) : ℂ :=
  ((m:ℂ)^n)⁻¹ * fourier (fun c => f ⟨p,c⟩) r

theorem deckFourierExpansion (f : Deck m n → ℂ) (g : Deck m n) :
    ∑ r : Fin n → ZMod m, lift r (deckCoeff f r) g = f g := by
  classical
  unfold lift deckCoeff
  calc
    _ = ((m:ℂ)^n)⁻¹ * ∑ r : Fin n → ZMod m,
      phase r g.color * fourier (fun c => f ⟨g.pos,c⟩) r := by
        rw [mul_sum]
        apply sum_congr rfl
        intro r hr
        ring
    _ = _ := by
      rw [fourier_inversion_scaled]
      have h : (m:ℂ)^n ≠ 0 := pow_ne_zero _ (by exact_mod_cast (NeZero.ne m))
      rw [← mul_assoc, inv_mul_cancel₀ h, one_mul]


theorem phase_pair (r s c : Fin n → ZMod m) :
    phase r (-c) * phase s c = phase (s-r) c := by
  rw [phase_symm, phase_symm s c]
  have h : phase (-c) r = phase c (-r) := by
    unfold phase
    congr 1
    apply sum_congr rfl
    intro i hi
    simp
  rw [h, ← phase_add, phase_symm]
  congr 1
  abel

theorem deckCoeff_lift (r s : Fin n → ZMod m) (u : Equiv.Perm (Fin n) → ℂ)
    (p : Equiv.Perm (Fin n)) :
    deckCoeff (lift s u) r p = if s=r then u p else 0 := by
  classical
  unfold deckCoeff fourier lift
  simp only
  simp_rw [← mul_assoc, phase_pair, ← sum_mul, sum_phase_charge]
  by_cases h : s=r
  · subst s
    have h0 : (m:ℂ)^n ≠ 0 := pow_ne_zero _ (by exact_mod_cast (NeZero.ne m))
    simp [h0, ← mul_assoc]
  · simp [sub_ne_zero.mpr h,h]

theorem lap_sum {I : Type*} [Fintype I] (f : I → Deck m n → ℂ) (g : Deck m n) :
    lap (fun g' => ∑ i, f i g') g = ∑ i, lap (f i) g := by
  unfold lap
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  rw [sum_sub_distrib]
  simp_rw [add_div]
  rw [sum_add_distrib]
  simp_rw [div_eq_mul_inv, ← sum_mul]

theorem deckCoeff_sum {I : Type*} [Fintype I] (f : I → Deck m n → ℂ)
    (r : Fin n → ZMod m) (p : Equiv.Perm (Fin n)) :
    deckCoeff (fun g => ∑ i, f i g) r p = ∑ i, deckCoeff (f i) r p := by
  unfold deckCoeff fourier
  simp_rw [mul_sum]
  rw [sum_comm]

theorem sectorCoeff_lap (f : Deck m n → ℂ) (r : Fin n → ZMod m)
    (p : Equiv.Perm (Fin n)) :
    deckCoeff (lap f) r p = sectorLap r (deckCoeff f r) p := by
  classical
  have hf : (lap f) = fun g => ∑ s : Fin n → ZMod m,
      lift s (sectorLap s (deckCoeff f s)) g := by
    funext g
    conv_lhs => rw [show f = (fun t => ∑ s : Fin n → ZMod m, lift s (deckCoeff f s) t) from
      funext (fun t => (deckFourierExpansion f t).symm)]
    rw [lap_sum]
    apply sum_congr rfl
    intro s hs
    exact sector_intertwines s (deckCoeff f s) g
  rw [hf, deckCoeff_sum]
  simp_rw [deckCoeff_lift, sum_ite_eq', mem_univ, ite_true]

end
end Pancake
