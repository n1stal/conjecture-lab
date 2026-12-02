module

public import PancakeBurntGap

@[expose] public section

-- These seven options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false

namespace Pancake
open scoped BigOperators ComplexConjugate
open Finset Complex
noncomputable section
variable {m n : ℕ} [NeZero m]

theorem deckMean_lift_nonzero (r:Fin n→ZMod m) (hr:r≠0) (u:Perm n→ℂ) :
    deckMean (lift r u)=0 := by
  unfold deckMean lift
  simp_rw [←sum_mul,sum_phase_charge,ite_eq_right hr,zero_mul,sum_const_zero]

theorem sector_bound_from_deck (t:ℝ)
    (hsmall:∀ f:Deck m n→ℂ,deckMean f=0→t*deckNorm f≤deckEnergy f)
    (r:Fin n→ZMod m) (hr:r≠0) (u:Perm n→ℂ) : t*posNorm u≤posEnergy r u := by
  have hh := hsmall (lift r u) (deckMean_lift_nonzero r hr u)
  rw [deckNorm_lift,deckEnergy_lift] at hh
  have hp : 0<(m:ℝ)^n := pow_pos (by exact_mod_cast NeZero.pos m) _
  by_contra hbad
  have he := mul_lt_mul_of_pos_left (lt_of_not_ge hbad) hp
  nlinarith

theorem sector_burnt_nonzero (r:Fin n→ZMod 2) (hr:r≠0) (hn:0<n) (u:Perm n→ℂ) :
    beta2 n*posNorm u≤posEnergy r u :=
  sector_bound_from_deck _ (burnt_gap_lower n hn) r hr u

def weight (r:Fin n→ZMod m) (p:Perm n) (k:Fin n) : ℝ :=
  (root (chargeSum r p k)).re

theorem abs_weight_le_one (r:Fin n→ZMod m) (p:Perm n) (k:Fin n) :
    |weight r p k|≤1 := by
  unfold weight
  rw [root_re]
  exact Real.abs_cos_le_one _

theorem weight_flip (r:Fin n→ZMod m) (p:Perm n) (k:Fin n) :
    weight r (posFlip k p) k=weight r p k := by simp [weight,chargeSum_posFlip]

theorem re_conj_mul_abs (z w:ℂ) :
    |(conj z*w).re|≤(Complex.normSq z+Complex.normSq w)/2 := by
  rw [abs_le]
  constructor
  · have h := Complex.normSq_nonneg (z+w)
    simp [Complex.normSq_apply,Complex.mul_re] at h ⊢
    nlinarith
  · have h := Complex.normSq_nonneg (z-w)
    simp [Complex.normSq_apply,Complex.mul_re] at h ⊢
    nlinarith

theorem weighted_transfer_bound (c:ℝ) (z w:ℂ) :
    c*(conj z*w).re≤|c| *((Complex.normSq z+Complex.normSq w)/2) := by
  calc
    _ ≤ |c*(conj z*w).re| := le_abs_self _
    _ = |c| *|(conj z*w).re| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (re_conj_mul_abs z w) (abs_nonneg c)

theorem posEnergy_expand (r:Fin n→ZMod m) (u:Perm n→ℂ) :
    posEnergy r u=∑ p,∑ k:Fin n,
      (Complex.normSq (u p)-weight r p k*(conj (u p)*u (posFlip k p)).re) := by
  unfold posEnergy posInner sectorLap
  simp only [mul_sum,Complex.re_sum]
  apply sum_congr rfl
  intro p hp
  apply sum_congr rfl
  intro k hk
  simp [Complex.normSq_apply,Complex.mul_re,Complex.sub_re,Complex.sub_im,weight,posFlip]
  ring

theorem posEnergy_potential (r:Fin n→ZMod m) (u:Perm n→ℂ) :
    (∑ p,∑ k:Fin n,(1-|weight r p k|)*Complex.normSq (u p))≤posEnergy r u := by
  rw [posEnergy_expand]
  have h : (∑ p,∑ k:Fin n,
      (Complex.normSq (u p)-|weight r p k| *((Complex.normSq (u p)+
       Complex.normSq (u (posFlip k p)))/2))) ≤
      ∑ p,∑ k:Fin n,(Complex.normSq (u p)-weight r p k*(conj (u p)*u (posFlip k p)).re) := by
    apply sum_le_sum
    intro p hp
    apply sum_le_sum
    intro k hk
    linarith [weighted_transfer_bound (weight r p k) (u p) (u (posFlip k p))]
  have heq : (∑ p,∑ k:Fin n,
      (Complex.normSq (u p)-|weight r p k| *((Complex.normSq (u p)+
       Complex.normSq (u (posFlip k p)))/2))) =
      ∑ p,∑ k:Fin n,(1-|weight r p k|)*Complex.normSq (u p) := by
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro k hk
    have hinv : (∑ p:Perm n,|weight r p k| *Complex.normSq (u (posFlip k p))) =
        ∑ p:Perm n,|weight r p k| *Complex.normSq (u p) := by
      calc
        _ = ∑ p:Perm n,|weight r (posFlip k p) k| *Complex.normSq (u (posFlip k p)) := by
          apply sum_congr rfl
          intro p hp
          rw [weight_flip]
        _ = _ := (posFlipEquiv k).sum_comp (fun p=>|weight r p k| *Complex.normSq (u p))
    have he (p:Perm n) :
        |weight r p k| *((Complex.normSq (u p)+Complex.normSq (u (posFlip k p)))/2)
        =(1/2:ℝ)*(|weight r p k| *Complex.normSq (u p)+
         |weight r p k| *Complex.normSq (u (posFlip k p))) := by ring
    simp_rw [he,sum_sub_distrib,←mul_sum,sum_add_distrib,hinv,sub_mul,one_mul]
    rw [sum_sub_distrib]
    ring
  rwa [heq] at h

/-- The row-potential lower bound applies independently to every
permutation representation of any Fourier sector. -/
theorem sector_bound_of_potential (r:Fin n→ZMod m) (t:ℝ)
    (h:∀ p:Perm n,t ≤ (∑ k : Fin n, ((1:ℝ) - |weight r p k|))) (u:Perm n→ℂ) :
    t*posNorm u≤posEnergy r u := by
  have hh := posEnergy_potential r u
  rw [posNorm_eq_normSq,mul_sum]
  apply le_trans _ hh
  apply sum_le_sum
  intro p hp
  rw [←sum_mul]
  apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
  exact h p

end
end Pancake
