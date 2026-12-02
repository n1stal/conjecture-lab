module

public import PancakeEven
public import PositivePairModel
public import Mathlib.Analysis.Real.Sqrt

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
variable {I Q K:Type*} [Fintype I] [Fintype Q] [DecidableEq Q] [Fintype K]

def aggFiber (π:I→Q) (q:Q) : Finset I:=univ.filter (fun i=>π i=q)

def aggNorm (π:I→Q) (u:I→ℂ) (q:Q) : ℝ :=
  Real.sqrt (∑ i∈aggFiber π q,Complex.normSq (u i))

theorem aggNorm_sq (π:I→Q) (u:I→ℂ) (q:Q) :
    (aggNorm π u q)^2=∑ i∈aggFiber π q,Complex.normSq (u i) := by
  unfold aggNorm
  exact Real.sq_sqrt (sum_nonneg (fun _ _=>Complex.normSq_nonneg _))

theorem aggNorm_nonneg (π:I→Q) (u:I→ℂ) (q:Q) : 0≤aggNorm π u q := Real.sqrt_nonneg _

theorem sum_aggFiber {R:Type*} [AddCommMonoid R] (π:I→Q) (f:I→R) :
    ∑ q,∑ i∈aggFiber π q,f i=∑ i,f i := by
  classical
  unfold aggFiber
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  simp

theorem sum_aggNorm (π:I→Q) (u:I→ℂ) :
    ∑ q,(aggNorm π u q)^2=∑ i,Complex.normSq (u i) := by
  simp_rw [aggNorm_sq]
  exact sum_aggFiber π _

theorem aggFiber_translate (π:I→Q) (σ:I→I) (τ:Q→Q)
    (hσ:Function.Involutive σ) (hτ:Function.Involutive τ)
    (hπ:∀i,π (σ i)=τ (π i)) (q:Q) (f:I→ℝ):
    ∑ i∈aggFiber π q,f (σ i)=∑ j∈aggFiber π (τ q),f j := by
  apply sum_bij (fun i _=>σ i)
  · intro i hi
    simp [aggFiber] at hi ⊢
    rw [hπ,hi]
  · intro i hi j hj he
    exact hσ.injective he
  · intro j hj
    have hp:π j=τ q:=by simpa [aggFiber] using hj
    refine ⟨σ j,?_,hσ j⟩
    simp [aggFiber,hπ,hp,hτ q]
  · intros
    rfl

theorem agg_cauchy (π:I→Q) (σ:I→I) (τ:Q→Q)
    (hσ:Function.Involutive σ) (hτ:Function.Involutive τ)
    (hπ:∀i,π (σ i)=τ (π i)) (q:Q) (u:I→ℂ) :
    ∑ i∈aggFiber π q,‖u i‖*‖u (σ i)‖ ≤ aggNorm π u q*aggNorm π u (τ q) := by
  have h:=Real.sum_mul_le_sqrt_mul_sqrt (aggFiber π q) (fun i=>‖u i‖) (fun i=>‖u (σ i)‖)
  unfold aggNorm
  rw [←aggFiber_translate π σ τ hσ hτ hπ q (fun i=>Complex.normSq (u i))]
  simpa [Complex.normSq_eq_norm_sq] using h

/-- Exact norm aggregation over any involution-equivariant finite projection.
A pointwise extra bonus (e.g. from a negative self-loop) is preserved. -/
theorem aggregate_energy (π:I→Q) (σ:K→I→I) (τ:K→Q→Q)
    (hσ:∀k,Function.Involutive (σ k)) (hτ:∀k,Function.Involutive (τ k))
    (hπ:∀k i,π (σ k i)=τ k (π i)) (w:I→K→ℝ) (c:Q→K→ℝ) (b:Q→K→ℝ)
    (hc:∀q k,0≤c q k) (u:I→ℂ)
    (hpoint:∀i k,w i k*(conj (u i)*u (σ k i)).re ≤
      c (π i) k*‖u i‖*‖u (σ k i)‖-b (π i) k*Complex.normSq (u i)) :
    (∑ q:Q,∑ k:K,((aggNorm π u q)^2-c q k*aggNorm π u q*aggNorm π u (τ k q)+b q k*(aggNorm π u q)^2))
      ≤ ∑ i:I,∑ k:K,(Complex.normSq (u i)-w i k*(conj (u i)*u (σ k i)).re) := by
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_le_sum
  intro k hk
  rw [←sum_aggFiber π]
  apply sum_le_sum
  intro q hq
  have hsum : ∑ i∈aggFiber π q,
      (Complex.normSq (u i)-c q k*(‖u i‖*‖u (σ k i)‖)+b q k*Complex.normSq (u i)) ≤
      ∑ i∈aggFiber π q,(Complex.normSq (u i)-w i k*(conj (u i)*u (σ k i)).re) := by
    apply sum_le_sum
    intro i hi
    have hpi : π i=q:=by simpa [aggFiber] using hi
    have h:=hpoint i k
    rw [hpi] at h
    linarith
  apply le_trans _ hsum
  rw [aggNorm_sq,sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum]
  have hh:=mul_le_mul_of_nonneg_left (agg_cauchy π (σ k) (τ k) (hσ k) (hτ k) (hπ k) q u) (hc q k)
  linarith

theorem transfer_abs_norm (w c:ℝ) (z v:ℂ) (h:|w|≤c) :
    w*(conj z*v).re≤c*‖z‖*‖v‖ := by
  calc
    _≤ |w*(conj z*v).re|:=le_abs_self _
    _= |w| *|(conj z*v).re|:=abs_mul _ _
    _≤ |w| *‖conj z*v‖:=mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)
    _≤c*‖conj z*v‖:=mul_le_mul_of_nonneg_right h (norm_nonneg _)
    _=_:=by rw [norm_mul,Complex.norm_conj];ring

end
end Pancake
