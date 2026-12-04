module
public import PhysicalMoment
public import IntegerSorting

/-! The literal Pauli Rényi formula and the integer-order sorting consequence. -/
@[expose] public section
noncomputable section
namespace E27
open scoped BigOperators
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

/-- For every positive integer Rényi order at least two, simultaneous
computational-basis sorting minimizes the actual Pauli-based entropy
among all simultaneous Schmidt-label permutations. -/
theorem actual_integer_sorting {n}(f:H n→ℝ)(hf:∀x,0≤f x)(hnz:∃x,f x≠0)
    (hs:sortedCB f)(m:ℕ)(hm:2≤m)(p:Equiv.Perm (H n)):
    stabilizerRenyi f m≤stabilizerRenyi (f∘p) m:=by
  classical
  have hS:=normSq_pos f hnz
  have hSp:0<normSq (f∘p):=by rw[normSq_permute];exact hS
  have hmR:0<2*(m:ℝ):=by exact_mod_cast (show 0<2*m by omega)
  have hd:0<(Fintype.card (H n):ℝ):=by exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(0:H n)⟩)
  have hM:=sortedCB_maximizes_moment f hf hs (2*m) (by omega) p
  rw[←absMoment_even,←absMoment_even] at hM
  have hW:actualMoment (f∘p) (2*(m:ℝ))≤actualMoment f (2*(m:ℝ)):=by
    rw[actualMoment_walsh _ hSp _ hmR,actualMoment_walsh _ hS _ hmR,normSq_permute]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM hd.le) (Real.rpow_nonneg hS.le _)
  have hp:0<actualMoment (f∘p) (2*(m:ℝ))/(Fintype.card (H n):ℝ)^2:=by
    rw[actualMoment_walsh _ hSp _ hmR]
    exact div_pos (div_pos (mul_pos hd (absWalshMoment_pos _ hSp _)) (Real.rpow_pos_of_pos hSp _)) (sq_pos_of_pos hd)
  have hlog:=Real.log_le_log hp (div_le_div_of_nonneg_right hW (sq_nonneg _))
  have hlg:0<Real.log 2:=Real.log_pos (by norm_num)
  have hneg:1-(m:ℝ)<0:=by exact_mod_cast (show (1:ℤ)-(m:ℤ)<0 by omega)
  unfold stabilizerRenyi
  exact div_le_div_of_nonpos_of_le hneg.le (div_le_div_of_nonneg_right hlog hlg.le)

#print axioms actual_integer_sorting
end E27
end
