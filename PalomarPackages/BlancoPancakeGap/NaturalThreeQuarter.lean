module

public import NaturalRatio

@[expose] public section

-- These options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
namespace Pancake
open scoped BigOperators
open Finset
noncomputable section
set_option maxHeartbeats 1500000

theorem beta2_five_lower : (3/4:ℝ)≤beta2 5:=by
  apply beta2_of_real_lower (by decide)
  intro x
  have h : realEnergy x-(3/4:ℝ)*realNorm x =
      (1/4:ℝ)*(x 0+4*x 4)^2+
      (5/4:ℝ)*(x 1+(4/5:ℝ)*x 3+(4/5:ℝ)*x 4)^2+
      (13/4:ℝ)*(x 2+(4/13:ℝ)*x 3+(4/13:ℝ)*x 4)^2+
      (817/260:ℝ)*(x 3-(28/817:ℝ)*x 4)^2+
      (453/3268:ℝ)*(x 4)^2:=by
    unfold realEnergy realNorm thresholdSum
    simp [Fin.sum_univ_succ]
    ring
  have hh:0≤realEnergy x-(3/4:ℝ)*realNorm x:=by rw [h];positivity
  linarith

theorem dualS_four_lower {l:ℕ}(hl:4≤ l):
    (4:ℝ)≤(l+2:ℝ)-dualS l:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hl
  clear hl
  induction k with
  | zero => norm_num [dualS,harmonic,Fin.sum_univ_succ]
  | succ k ih =>
    let l:ℕ:=4+k
    have hh: (l:ℝ)/(l+1:ℝ)≤((l:ℝ)+1)/(l+2:ℝ):=by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      ring_nf
      linarith
    have hh2:2/((l:ℝ)+1)≤1:=by
      apply (div_le_iff₀ (by positivity)).mpr
      have hlR:(4:ℝ)≤l:=by exact_mod_cast (show 4≤l by dsimp[l];omega)
      linarith
    change 4≤(l+2:ℝ)-dualS l at ih
    change 4≤((l+1:ℕ):ℝ)+2-dualS (l+1)
    unfold dualS at ih ⊢
    rw [harmonic_succ]
    push_cast
    have he:(l:ℝ)+1+1=(l:ℝ)+2:=by ring
    rw [he]
    ring_nf at hh hh2 ih ⊢
    linarith only [hh,hh2,ih]

theorem beta2_ge_three_quarters {n:ℕ}(h:5≤n):(3/4:ℝ)≤beta2 n:=by
  by_cases he:n=5
  · subst n; exact beta2_five_lower
  · have hn:6≤ n:=by omega
    obtain ⟨l,rfl⟩:=Nat.exists_eq_add_of_le (show 2≤ n by omega)
    rw [Nat.add_comm]
    have hh:=dualS_four_lower (show 4≤l by omega)
    have hden:0<(l+2:ℝ)-dualS l:=by linarith
    have H:=beta2_lower_schur hden
    apply le_trans _ H
    have hq:1/((l+2:ℝ)-dualS l)≤1/4:=div_le_div_of_nonneg_left (by norm_num) (by norm_num) hh
    linarith

#print axioms beta2_ge_three_quarters
end
end Pancake
