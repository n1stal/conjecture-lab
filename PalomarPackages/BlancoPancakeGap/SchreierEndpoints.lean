module

public import SchreierFourier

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
open scoped BigOperators
open Complex
noncomputable section
variable {m n:ℕ} [NeZero m]
set_option maxHeartbeats 1500000

def maxCos (m:ℕ):ℝ:=Real.cos (2*Real.pi/(m:ℝ))

theorem root_re_interval (hm:2≤ m)(r:ZMod m)(hr:r≠0):
    -1≤(root r).re ∧ (root r).re≤ maxCos m:=by
  rw [root_re]
  refine ⟨Real.neg_one_le_cos _,?_⟩
  let j:=min r.val (m-r.val)
  have hrv:r.val< m:=ZMod.val_lt r
  have hrp:0< r.val:=by
    by_contra h
    apply hr
    exact (ZMod.val_eq_zero r).mp (by omega)
  have hj:1≤ j:=by dsimp [j];omega
  have hmj:2*j≤ m:=by dsimp [j];omega
  let a:ℝ:=2*Real.pi/(m:ℝ)
  let b:ℝ:=2*Real.pi*(j:ℝ)/(m:ℝ)
  have hp:0<(m:ℝ):=by exact_mod_cast (show 0< m by omega)
  have hjR:(1:ℝ)≤ j:=by exact_mod_cast hj
  have hmjR:2*(j:ℝ)≤ m:=by exact_mod_cast hmj
  have hab:a≤ b:=by
    unfold a b
    apply div_le_div_of_nonneg_right _ hp.le
    nlinarith [Real.pi_pos]
  have hba:0≤ a:=by unfold a;positivity
  have hbp:b≤ Real.pi:=by
    unfold b
    apply (div_le_iff₀ hp).mpr
    nlinarith [Real.pi_pos]
  have hcos:Real.cos b≤ Real.cos a:=
    Real.antitoneOn_cos ⟨hba,hab.trans hbp⟩ ⟨hba.trans hab,hbp⟩ hab
  have he:Real.cos (2*Real.pi*(r.val:ℝ)/(m:ℝ))=Real.cos b:=by
    unfold b j
    by_cases h:r.val≤ m-r.val
    · rw [min_eq_left h]
    · rw [min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge h))]
      rw [Nat.cast_sub hrv.le]
      have hE:2*Real.pi*((m:ℝ)-(r.val:ℝ))/(m:ℝ)=2*Real.pi-2*Real.pi*(r.val:ℝ)/(m:ℝ):=by field_simp
      rw [hE,Real.cos_two_pi_sub]
  rw [he]
  exact hcos

omit [NeZero m] in
theorem maxCos_nonneg (hm:4≤ m):0≤ maxCos m:=by
  have hpos:0<(m:ℝ):=by exact_mod_cast (show 0< m by omega)
  have hmR:(4:ℝ)≤ m:=by exact_mod_cast hm
  unfold maxCos
  apply Real.cos_nonneg_of_mem_Icc
  constructor
  · have hp:0≤ 2*Real.pi/(m:ℝ):=by positivity
    linarith [Real.pi_pos]
  · apply (div_le_iff₀ hpos).mpr
    nlinarith [Real.pi_pos]

theorem schreier_endpoint_lower (hm:4≤ m)(hn:0< n)(t:ℝ)(ht:t≤ 1)
    (hneg:t≤ beta2 n)(hpos:t≤ naturalBeta n (maxCos m))
    (f:SchreierState m n→ℂ)(hmean:schreierMean f=0):
    t*schreierNorm f≤ schreierEnergy f:=by
  apply schreier_lower_all t ht _ f hmean
  intro r hr
  obtain ⟨hl,hu⟩:=root_re_interval (by omega) r hr
  let c:=maxCos m
  let s:ℝ:=(c-(root r).re)/(c+1)
  have hc:0< c+1:=by linarith [maxCos_nonneg hm]
  have hs0:0≤ s:=by unfold s;exact div_nonneg (sub_nonneg.mpr hu) hc.le
  have hs1:s≤ 1:=by
    unfold s
    apply (div_le_iff₀ hc).mpr
    linarith
  have he:s*(-1)+(1-s)*c=(root r).re:=by
    unfold s
    field_simp
    ring
  have hh:=naturalBeta_endpoint_lower (-1) c s hn hs0 hs1
  rw [he,naturalBeta_neg_one] at hh
  exact (le_min hneg hpos).trans hh

#print axioms schreier_endpoint_lower
end
end Pancake
