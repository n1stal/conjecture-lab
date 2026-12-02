module

public import SchreierEndpoints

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
set_option maxHeartbeats 1500000

theorem maxCos_root_one {m:ℕ}[NeZero m](hm:2≤ m):
    (root (1:ZMod m)).re=maxCos m:=by
  rw [root_re,ZMod.val_one'' (by omega),maxCos]
  norm_num

theorem maxCos_mono {m k:ℕ}(hm:2≤ m)(hk:m≤ k):maxCos m≤ maxCos k:=by
  unfold maxCos
  have hmR:(2:ℝ)≤ m:=by exact_mod_cast hm
  have hkR:(m:ℝ)≤ k:=by exact_mod_cast hk
  have hp:0<(m:ℝ):=by linarith
  have hkp:0<(k:ℝ):=by linarith
  have hab:2*Real.pi/(k:ℝ)≤ 2*Real.pi/(m:ℝ):=
    div_le_div_of_nonneg_left (by positivity) hp hkR
  have hmp:2*Real.pi/(m:ℝ)≤ Real.pi:=by
    apply (div_le_iff₀ hp).mpr
    nlinarith [Real.pi_pos]
  exact Real.antitoneOn_cos ⟨by positivity,hab.trans hmp⟩ ⟨by positivity,hmp⟩ hab

theorem maxCos_lt_one {m:ℕ}(hm:2≤ m):maxCos m< 1:=by
  have hmR:(2:ℝ)≤ m:=by exact_mod_cast hm
  have hp:0<(m:ℝ):=by linarith
  have hmp:2*Real.pi/(m:ℝ)≤ Real.pi:=by
    apply (div_le_iff₀ hp).mpr
    nlinarith [Real.pi_pos]
  have hpos:0< 2*Real.pi/(m:ℝ):=by positivity
  have h:=Real.strictAntiOn_cos (show (0:ℝ)∈Set.Icc 0 Real.pi from ⟨le_rfl,Real.pi_pos.le⟩)
    (show 2*Real.pi/(m:ℝ)∈Set.Icc 0 Real.pi from ⟨hpos.le,hmp⟩) hpos
  simpa [maxCos] using h

theorem cos7_poly : 8*(maxCos 7)^3+4*(maxCos 7)^2-4*maxCos 7-1=0:=by
  let z:=root (1:ZMod 7)
  have hsum:=sum_root_mul (m:=7) (1:ZMod 7)
  simp only [one_mul,ite_eq_right (by decide:(1:ZMod 7)≠0)] at hsum
  have hS:(∑i:ZMod 7,root i)=root (0:ZMod 7)+root (1:ZMod 7)+root (2:ZMod 7)+root (3:ZMod 7)+root (4:ZMod 7)+root (5:ZMod 7)+root (6:ZMod 7):=by
    have hu:(univ:Finset (ZMod 7))={0,1,2,3,4,5,6}:=by decide
    rw [hu,sum_insert (by decide:(0:ZMod 7)∉({1,2,3,4,5,6}:Finset (ZMod 7))),
      sum_insert (by decide:(1:ZMod 7)∉({2,3,4,5,6}:Finset (ZMod 7))),
      sum_insert (by decide:(2:ZMod 7)∉({3,4,5,6}:Finset (ZMod 7))),
      sum_insert (by decide:(3:ZMod 7)∉({4,5,6}:Finset (ZMod 7))),
      sum_insert (by decide:(4:ZMod 7)∉({5,6}:Finset (ZMod 7))),
      sum_insert (by decide:(5:ZMod 7)∉({6}:Finset (ZMod 7))),sum_singleton]
    ring
  rw [hS,root_zero,show (6:ZMod 7)= -1 by decide,root_neg,show (5:ZMod 7)= -2 by decide,root_neg,
    show (4:ZMod 7)= -3 by decide,root_neg] at hsum
  have h2:root (2:ZMod 7)=z*z:=by rw [show (2:ZMod 7)=1+1 by decide,root_add]
  have h3:root (3:ZMod 7)=z*z*z:=by rw [show (3:ZMod 7)=2+1 by decide,root_add,h2]
  rw [h2,h3] at hsum
  have hr:=congrArg Complex.re hsum
  change (1+z+z*z+z*z*z+conj (z*z*z)+conj (z*z)+conj z).re=0 at hr
  simp [Complex.mul_re,Complex.mul_im] at hr
  have hn:Complex.normSq z=1:=by rw [Complex.normSq_eq_norm_sq];change ‖root (1:ZMod 7)‖^2=1;rw [root_norm];norm_num
  rw [Complex.normSq_apply] at hn
  have hpol:8*z.re^3+4*z.re^2-4*z.re-1=0:=by nlinarith only [hr,hn,congrArg (fun a:ℝ=>z.re*a) hn]
  rw [←maxCos_root_one (m:=7) (by omega)]
  exact hpol

theorem cos7_gt_half : (1/2:ℝ)< maxCos 7:=by
  unfold maxCos
  have h1:0≤ 2*Real.pi/(7:ℝ):=by positivity
  have h2:2*Real.pi/(7:ℝ)< Real.pi/3:=by linarith [Real.pi_pos]
  have h3:Real.pi/3≤ Real.pi:=by linarith [Real.pi_pos]
  have h:=Real.strictAntiOn_cos ⟨h1,h2.le.trans h3⟩ ⟨h1.trans h2.le,h3⟩ h2
  norm_num at h
  simpa [Real.cos_pi_div_three] using h

theorem maxCos_ge_623 {m:ℕ}(hm:7≤ m):(623/1000:ℝ)< maxCos m:=by
  have h7:(623/1000:ℝ)< maxCos 7:=by
    by_contra hbad
    have h:=le_of_not_gt hbad
    have h0:=cos7_gt_half
    have h3: (maxCos 7)^3≤(623/1000:ℝ)^3:=pow_le_pow_left₀ (by linarith) h 3
    have h2:(maxCos 7-1/2)^2≤((623/1000:ℝ)-1/2)^2:=pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith only [cos7_poly,h3,h2]
  exact h7.trans_le (maxCos_mono (by norm_num) hm)
#print axioms maxCos_ge_623
end
end Pancake
