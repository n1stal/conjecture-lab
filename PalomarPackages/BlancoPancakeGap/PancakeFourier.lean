module

public import PancakePrefix
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Pancake
open scoped BigOperators ComplexConjugate
open Finset Complex
noncomputable section
variable {m n : ℕ} [NeZero m]

/-- Canonical m-th root of unity character on Z/m. -/
def root (x : ZMod m) : ℂ :=
  ((AddCircle.toCircle (ZMod.toAddCircle x) : Circle) : ℂ)

@[simp] theorem root_zero : root (0 : ZMod m) = 1 := by
  simp [root]

theorem root_add (x y : ZMod m) : root (x+y) = root x * root y := by
  simp [root, AddCircle.toCircle_add]

theorem root_neg (x : ZMod m) : root (-x) = conj (root x) := by
  unfold root
  rw [map_neg, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]

@[simp] theorem root_norm (x : ZMod m) : ‖root x‖ = 1 := by
  simp [root]

theorem root_injective : Function.Injective (root : ZMod m → ℂ) := by
  intro x y h
  apply ZMod.toAddCircle_injective m
  apply AddCircle.injective_toCircle (by norm_num : (1:ℝ) ≠ 0)
  exact Subtype.coe_injective h

theorem root_eq_one_iff (x : ZMod m) : root x = 1 ↔ x = 0 := by
  rw [← root_zero (m:=m)]
  exact root_injective.eq_iff

theorem sum_root_mul (t : ZMod m) : ∑ x : ZMod m, root (t*x) = if t=0 then (m:ℂ) else 0 := by
  classical
  split_ifs with h
  · simp [h, ZMod.card]
  · let s : ℂ := ∑ x : ZMod m, root (t*x)
    have hz : s = s * root t := by
      calc
        s = ∑ x : ZMod m, root (t*(x+1)) := by
          exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod m)) _ _ (by intro x; rfl) |>.symm
        _ = ∑ x : ZMod m, root (t*x) * root t := by
          apply sum_congr rfl
          intro x hx
          rw [mul_add, mul_one, root_add]
        _ = s * root t := by rw [sum_mul]
    have hne : root t ≠ 1 := fun he => h ((root_eq_one_iff t).mp he)
    by_contra hs
    have hev := mul_left_cancel₀ hs (show s * 1 = s * root t by simpa using hz)
    exact hne hev.symm

/-- Multivariate finite Fourier character on colors, indexed by charges. -/
def phase (r c : Fin n → ZMod m) : ℂ := root (∑ i, r i*c i)

@[simp] theorem phase_zero (r : Fin n → ZMod m) : phase r 0 = 1 := by simp [phase]

theorem phase_add (r c d : Fin n → ZMod m) : phase r (c+d) = phase r c * phase r d := by
  simp [phase, mul_add, sum_add_distrib, root_add]

theorem phase_neg (r c : Fin n → ZMod m) : phase r (-c) = conj (phase r c) := by
  simp [phase, mul_neg, sum_neg_distrib, root_neg]

theorem phase_prod (r c : Fin n → ZMod m) : phase r c = ∏ i, root (r i*c i) := by
  unfold phase
  classical
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [sum_insert, prod_insert, ha, root_add, ih]

theorem sum_phase (c : Fin n → ZMod m) :
    ∑ r : Fin n → ZMod m, phase r c = if c=0 then (m:ℂ)^n else 0 := by
  classical
  simp only [phase_prod]
  have h : (∑ r : Fin n → ZMod m, ∏ i, root (r i * c i)) =
      ∏ i, ∑ r : ZMod m, root (c i * r) := by
    rw [Fintype.prod_sum]
    apply sum_congr rfl
    intro r hr
    apply prod_congr rfl
    intro i hi
    rw [mul_comm]
  rw [h]
  simp_rw [sum_root_mul]
  by_cases hc : c=0
  · subst c
    simp
  · rw [ite_eq_right hc]
    obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
      by_contra h
      push Not at h
      exact hc (funext h)
    apply prod_eq_zero (mem_univ i)
    simp [hi]


theorem phase_symm (r c : Fin n → ZMod m) : phase r c = phase c r := by
  unfold phase
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [mul_comm]

theorem sum_phase_charge (r : Fin n → ZMod m) :
    ∑ c : Fin n → ZMod m, phase r c = if r=0 then (m:ℂ)^n else 0 := by
  simp_rw [phase_symm r]
  exact sum_phase r

def fourier (f : (Fin n → ZMod m) → ℂ) (r : Fin n → ZMod m) : ℂ :=
  ∑ c, phase r (-c) * f c

theorem fourier_inversion_scaled (f : (Fin n → ZMod m) → ℂ) (c : Fin n → ZMod m) :
    ∑ r : Fin n → ZMod m, phase r c * fourier f r = (m:ℂ)^n * f c := by
  classical
  unfold fourier
  simp_rw [mul_sum]
  rw [sum_comm]
  simp_rw [← mul_assoc, ← phase_add, ← sum_mul, sum_phase]
  have heq (d : Fin n → ZMod m) : c + -d = 0 ↔ d = c := by
    rw [add_neg_eq_zero]
    exact eq_comm
  simp_rw [heq, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]

end
end Pancake
