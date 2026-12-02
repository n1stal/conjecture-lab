module

public import PairM6Finite

@[expose] public section

-- These seven options govern style-only diagnostics, not kernel or axiom checking.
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
set_option maxHeartbeats 2000000

theorem rd6_le (x:ℚ):rd6 x≤x:=by
  unfold rd6
  apply (div_le_iff₀ (by norm_num :0<(1000000:ℚ))).mpr
  have h:=Int.floor_le (1000000*x)
  linarith

theorem rd6_upper (x:ℚ):x≤rd6 x+1/1000000:=by
  unfold rd6
  have h:=Int.lt_floor_add_one (1000000*x)
  linarith

theorem D6Lower_le (n:ℕ)(e:ℚ)(d:ℕ):D6Lower n e d≤D6Rat n e d:=by
  unfold D6Lower D6Rat
  split_ifs
  · have h1:=rd6_le (p6Rat e d)
    have h2:=rd6_le (w6Rat e)
    have h3:rd6 (p6Rat e d)+rd6 (w6Rat e)/2≤p6Rat e d+w6Rat e/2:=by linarith
    have h4:=mul_le_mul_of_nonneg_left h3 (show 0≤((n-3:ℕ):ℚ) by positivity)
    linarith
  · have h1:=mul_le_mul_of_nonneg_left (rd6_le (p6Rat e d)) (show 0≤((n-d-1:ℕ):ℚ) by positivity)
    have h2:(∑j∈Ico 2 d,rd6 (p6Rat e j))≤∑j∈Ico 2 d,p6Rat e j:=sum_le_sum (fun j _=>rd6_le _)
    linarith [rd6_upper (w6Rat e)]

theorem q6Rat_le_upper (n:ℕ)(e:ℚ)(d:ℕ)(h:0<D6Lower n e d):q6Rat n e d≤q6Upper n e d:=by
  unfold q6Rat q6Upper
  exact div_le_div_of_nonneg_left (by norm_num) h (D6Lower_le n e d)

theorem check6_to_scalar {n:ℕ}(h:Check6 n)(hn:7≤n):
    (∀d∈Ico 2 n,0≤gapTRat (1/2) (e6Rat n) d ∧ 0<D6Rat n (e6Rat n) d ∧ 0<1+e6Rat n-q6Rat n (e6Rat n) d) ∧ 0≤center6Rat n:=by
  obtain ⟨hD,hC⟩:=h hn
  constructor
  · intro d hd
    obtain ⟨ha,hb,hc⟩:=hD d hd
    refine ⟨ha,lt_of_lt_of_le hb (D6Lower_le _ _ _),?_⟩
    linarith [q6Rat_le_upper n (e6Rat n) d hb]
  · apply le_trans hC
    unfold center6Lower center6Rat
    apply add_le_add_right
    apply sum_le_sum
    intro d hd
    obtain ⟨_,hD,hpos⟩:=hD d hd
    have hq:=q6Rat_le_upper n (e6Rat n) d hD
    have hpos2:0<1+e6Rat n-q6Rat n (e6Rat n) d:=by linarith
    apply le_trans (rd6_le _)
    apply (div_le_div_iff₀ hpos hpos2).mpr
    nlinarith only [hq]
#print axioms check6_to_scalar
end
end Pancake
