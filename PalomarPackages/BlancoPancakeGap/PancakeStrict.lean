module

public import PancakePairLift
public import SchreierEndpoints
public import PositiveEndpoint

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
variable {n m:ℕ} [NeZero m]

theorem root_one_maxCos (hm:2≤m):(root (1:ZMod m)).re=maxCos m:=by
  rw[root_re,maxCos]
  have hval:(1:ZMod m).val=1:=ZMod.val_one'' (by omega)
  rw[hval]
  norm_num

theorem maxCos_lt_one_for_gap (hm:4≤m):maxCos m<1:=by
  have hpos:0<(m:ℝ):=by exact_mod_cast (show 0<m by omega)
  have h4:(4:ℝ)≤m:=by exact_mod_cast hm
  have h0:0<2*Real.pi/(m:ℝ):=by positivity
  have hpi:2*Real.pi/(m:ℝ)≤Real.pi:=by
    apply (div_le_iff₀ hpos).mpr
    nlinarith[Real.pi_pos]
  unfold maxCos
  simpa using Real.strictAntiOn_cos ⟨by norm_num,Real.pi_pos.le⟩ ⟨h0.le,hpi⟩ h0

theorem schreier_gap_endpoint_min (hm:4≤m) (hn:2≤n):
    min (beta2 n) (naturalBeta n (maxCos m))≤normalizedSchreierGap m n:=by
  let t:=min (beta2 n) (naturalBeta n (maxCos m))
  have ht:t≤1:=(min_le_left _ _).trans (beta2_lt_one hn).le
  have hL:=schreier_endpoint_lower (m:=m) hm (by omega:0<n) t ht (min_le_left _ _) (min_le_right _ _)
  have hr:(1:ZMod m)≠0:=by
    intro h
    have he:=congrArg ZMod.val h
    rw[ZMod.val_one'' (by omega),ZMod.val_zero] at he
    omega
  obtain ⟨f,hmean,hN,hE⟩:=general_schreier_witness (m:=m) n (by omega) 1 hr
  unfold normalizedSchreierGap
  apply le_csInf
  · exact ⟨schreierEnergy f/schreierNorm f,f,hmean,hN,rfl⟩
  · intro a ha
    obtain ⟨f,hm,hN,he⟩:=ha
    rw[←he]
    exact (le_div_iff₀ hN).mpr (hL f hm)

theorem strict_of_negative_pair (hm:4≤m) (hn:2≤n) (hc:0<maxCos m)
    (hneg:∃v:PairState n→ℝ,0<pairNorm v∧pairEnergy (maxCos m) v<beta2 n*pairNorm v):
    normalizedFullGap m n<normalizedSchreierGap m n:=by
  let x:Fin n:=⟨0,by omega⟩
  let y:Fin n:=⟨1,by omega⟩
  have hxy:x≠y:=by intro h;have hh:=congrArg Fin.val h;change (0:ℕ)=1 at hh;omega
  have hr:(1:ZMod m)≠0:=by
    intro h
    have he:=congrArg ZMod.val h
    rw[ZMod.val_one'' (by omega),ZMod.val_zero] at he
    omega
  obtain ⟨v,hv,hN,hP⟩:=pair_strict_positive_endpoint hn (maxCos m) hc (maxCos_lt_one_for_gap hm)
  obtain ⟨w,hW,hB⟩:=hneg
  have hvU:=pair_gap_upper x y hxy (1:ZMod m) hr v hN
  have hwU:=pair_gap_upper x y hxy (1:ZMod m) hr w hW
  rw[root_one_maxCos (by omega)] at hvU hwU
  have hp:normalizedFullGap m n<naturalBeta n (maxCos m):=
    lt_of_le_of_lt hvU ((div_lt_iff₀ hN).mpr hP)
  have hb:normalizedFullGap m n<beta2 n:=
    lt_of_le_of_lt hwU ((div_lt_iff₀ hW).mpr hB)
  exact lt_of_lt_of_le (lt_min hb hp) (schreier_gap_endpoint_min hm hn)

end
end Pancake
