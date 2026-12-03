module
public import ModelDefs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
@[expose] public section

open Matrix Finset Complex
open scoped BigOperators ComplexConjugate ComplexOrder
namespace SongChen
noncomputable section

/-- Four equally spaced unit phases, using a finite exact sample rather than integration. -/
def phase (x : Fin 4) : ℂ := ![(1:ℂ), I, -1, -I] x

theorem phase_mul_conj (x : Fin 4) : phase x * conj (phase x) = 1 := by
  fin_cases x <;> simp [phase]

theorem phase_shift (x : Fin 4) : phase (x + 1) = I * phase x := by
  fin_cases x <;> simp [phase]

variable {α : Type*} [Fintype α] [DecidableEq α]

def phaseMonomial (θ : α → Fin 4) (i j k l : α) : ℂ :=
  conj (phase (θ i)) * phase (θ j) * conj (phase (θ k)) * phase (θ l)

def rotCoord (t : α) : (α → Fin 4) ≃ (α → Fin 4) :=
  Equiv.piCongrRight fun r => if r = t then Equiv.addRight 1 else Equiv.refl _

omit [Fintype α] in
theorem rotCoord_apply (t : α) (θ : α → Fin 4) (r : α) :
    rotCoord t θ r = if r = t then θ r + 1 else θ r := by
  unfold rotCoord
  by_cases h : r = t <;> simp [h]

omit [Fintype α] in
theorem monomial_rotate (θ : α → Fin 4) (i j k l t : α) :
    phaseMonomial (rotCoord t θ) i j k l =
      ((if i = t then -I else 1) * (if j = t then I else 1) *
       (if k = t then -I else 1) * (if l = t then I else 1)) *
        phaseMonomial θ i j k l := by
  simp only [phaseMonomial, rotCoord_apply]
  split_ifs <;> try simp only [phase_shift, map_mul, Complex.conj_I]
  all_goals ring

theorem monomial_sum_zero_of_rot (i j k l t : α)
    (h : ((if i = t then -I else 1) * (if j = t then I else 1) *
       (if k = t then -I else 1) * (if l = t then I else 1)) ≠ 1) :
    (∑ θ : α → Fin 4, phaseMonomial θ i j k l) = 0 := by
  let c : ℂ := ((if i = t then -I else 1) * (if j = t then I else 1) *
       (if k = t then -I else 1) * (if l = t then I else 1))
  have e := Fintype.sum_equiv (rotCoord t)
    (fun θ => phaseMonomial (rotCoord t θ) i j k l)
    (fun θ => phaseMonomial θ i j k l) (by intro θ; rfl)
  simp only [monomial_rotate, ← Finset.mul_sum] at e
  change c * (∑ θ : α → Fin 4, phaseMonomial θ i j k l) = _ at e
  have hz : (c - 1) * (∑ θ : α → Fin 4, phaseMonomial θ i j k l) = 0 := by
    rw [sub_mul, one_mul, e, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr h)

theorem monomial_sum_unbalanced (i j k l : α)
    (h1 : ¬(i = j ∧ k = l)) (h2 : ¬(i = l ∧ k = j)) :
    (∑ θ : α → Fin 4, phaseMonomial θ i j k l) = 0 := by
  by_cases hij : i = j
  · subst j
    have hkl : k ≠ l := fun e => h1 ⟨rfl,e⟩
    apply monomial_sum_zero_of_rot i i k l k
    by_cases hik : i = k <;> simp [hik, Ne.symm hkl]
    all_goals intro he; have := congrArg Complex.re he; norm_num at this
  · by_cases hil : i = l
    · subst l
      have hkj : k ≠ j := fun e => h2 ⟨rfl,e⟩
      apply monomial_sum_zero_of_rot i j k i k
      by_cases hik : i = k <;> simp [hik, Ne.symm hkj]
      all_goals intro he; have := congrArg Complex.re he; norm_num at this
    · apply monomial_sum_zero_of_rot i j k l i
      by_cases hki : k = i <;> simp [hki, Ne.symm hij, Ne.symm hil]
      all_goals intro he; have := congrArg Complex.re he; norm_num at this

def phaseMean (f : (α → ℂ) → ℂ) : ℂ :=
  (Fintype.card (α → Fin 4) : ℂ)⁻¹ * ∑ θ : α → Fin 4, f (fun i => phase (θ i))

def correctedMean (f : (α → ℂ) → ℂ) : ℂ := phaseMean f + ∑ i : α, f (Pi.single i 1)

theorem fourthMoment (i j k l : α) :
    correctedMean (fun z => conj (z i) * z j * conj (z k) * z l) =
      (if i = j ∧ k = l then 1 else 0) + (if i = l ∧ k = j then 1 else 0) := by
  classical
  have hcard : (Fintype.card (α → Fin 4) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hsingle : (∑ r : α, conj ((Pi.single r (1:ℂ) : α → ℂ) i) * (Pi.single r 1 : α → ℂ) j *
      conj ((Pi.single r 1 : α → ℂ) k) * (Pi.single r 1 : α → ℂ) l) =
      if i = j ∧ i = k ∧ i = l then 1 else 0 := by
    by_cases h : i = j ∧ i = k ∧ i = l
    · obtain ⟨rfl,rfl,rfl⟩ := h
      simp [Pi.single_apply]
    · rw [ite_eq_right h]
      apply Finset.sum_eq_zero
      intro r hr
      simp only [Pi.single_apply]
      by_cases hri : i = r <;> by_cases hrj : j = r <;> by_cases hrk : k = r <;> by_cases hrl : l = r <;>
        simp_all
  unfold correctedMean phaseMean
  rw [hsingle]
  change _⁻¹ * (∑ θ : α → Fin 4, phaseMonomial θ i j k l) + _ = _
  by_cases h1 : i = j ∧ k = l
  · obtain ⟨rfl,rfl⟩ := h1
    have hone : ∀ θ : α → Fin 4, phaseMonomial θ i i k k = 1 := by
      intro θ
      unfold phaseMonomial
      rw [mul_comm (conj (phase (θ i))) (phase (θ i)), phase_mul_conj, one_mul,
        mul_comm (conj (phase (θ k))) (phase (θ k)), phase_mul_conj]
    simp only [hone, sum_const, card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hcard]
    by_cases h : i = k <;> simp_all
  · by_cases h2 : i = l ∧ k = j
    · obtain ⟨rfl,rfl⟩ := h2
      have hone : ∀ θ : α → Fin 4, phaseMonomial θ i k k i = 1 := by
        intro θ
        unfold phaseMonomial
        calc
          _ = (phase (θ i) * conj (phase (θ i))) * (phase (θ k) * conj (phase (θ k))) := by ring
          _ = 1 := by rw [phase_mul_conj, phase_mul_conj, mul_one]
      simp only [hone, sum_const, card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hcard]
      by_cases h : i = k <;> simp_all
    · rw [monomial_sum_unbalanced i j k l h1 h2]
      have hn : ¬(i = j ∧ i = k ∧ i = l) := by intro h; exact h1 ⟨h.1,h.2.1.symm.trans h.2.2⟩
      simp [h1,h2,hn]

end
end SongChen
