module

public import SmallSixTrial
public import PancakeFiveRoots

@[expose] public section

-- These options govern style-only diagnostics, not kernel or axiom checking.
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
open Finset
noncomputable section
set_option maxHeartbeats 2000000

theorem pair_super_lower {n:ℕ}(c t:ℝ)(hc:0≤ c)(w:PairState n→ℝ)
    (hw:∀p,0< w p)
    (hrow:∀p,∑k:Fin n,pairWeight c p k*w (pairFlip p k)≤((n:ℝ)-t)*w p)
    (u:PairState n→ℝ):t*pairNorm u≤ pairEnergy c u:=by
  have hAM (p:PairState n)(k:Fin n):
      pairWeight c p k*u p*u (pairFlip p k)≤
      pairWeight c p k*((w (pairFlip p k)/w p)*(u p)^2+(w p/w (pairFlip p k))*(u (pairFlip p k))^2)/2:=by
    have hSq:0≤(u p/w p-u (pairFlip p k)/w (pairFlip p k))^2:=sq_nonneg _
    have hP:=mul_nonneg (mul_nonneg (hw p).le (hw (pairFlip p k)).le) hSq
    have hE:w p*w (pairFlip p k)*(u p/w p-u (pairFlip p k)/w (pairFlip p k))^2=
      (w (pairFlip p k)/w p)*(u p)^2+(w p/w (pairFlip p k))*(u (pairFlip p k))^2-2*u p*u (pairFlip p k):=by
      field_simp [ne_of_gt (hw p),ne_of_gt (hw (pairFlip p k))]
      ring
    rw [hE] at hP
    have hL:2*u p*u (pairFlip p k)≤
      (w (pairFlip p k)/w p)*(u p)^2+(w p/w (pairFlip p k))*(u (pairFlip p k))^2:=by linarith only [hP]
    have hM:=mul_le_mul_of_nonneg_left hL (pairWeight_nonneg c hc p k)
    linarith
  let A (p:PairState n)(k:Fin n):ℝ:=pairWeight c p k*(w (pairFlip p k)/w p)*(u p)^2
  let B (p:PairState n)(k:Fin n):ℝ:=pairWeight c p k*(w p/w (pairFlip p k))*(u (pairFlip p k))^2
  have hAB:(∑p:PairState n,∑k:Fin n,B p k)=∑p:PairState n,∑k:Fin n,A p k:=by
    rw [sum_comm]
    conv_rhs=>rw [sum_comm]
    apply sum_congr rfl
    intro k hk
    let e:Equiv.Perm (PairState n):=(pairFlip_involutive k).toPerm _
    calc
      _=∑p,A (e p) k:=by
        apply sum_congr rfl
        intro p hp
        unfold A B
        change _=pairWeight c (pairFlip p k) k*(w (pairFlip (pairFlip p k) k)/w (pairFlip p k))*(u (pairFlip p k))^2
        rw [pairWeight_flip,show pairFlip (pairFlip p k) k=p from pairFlip_involutive k p]
      _=_:=Equiv.sum_comp e (fun p=>A p k)
  have hAMsum:(∑p:PairState n,∑k:Fin n,pairWeight c p k*u p*u (pairFlip p k))≤
      (1/2:ℝ)*((∑p:PairState n,∑k:Fin n,A p k)+(∑p:PairState n,∑k:Fin n,B p k)):=by
    rw [←sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro p hp
    rw [←sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro k hk
    have h:=hAM p k
    unfold A B
    linarith [h]
  rw [hAB] at hAMsum
  have hAL:(∑p:PairState n,∑k:Fin n,A p k)≤((n:ℝ)-t)*pairNorm u:=by
    unfold pairNorm
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have he:(∑k:Fin n,A p k)=(u p)^2/w p*∑k:Fin n,pairWeight c p k*w (pairFlip p k):=by
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      unfold A
      ring
    rw [he]
    have hh:=mul_le_mul_of_nonneg_left (hrow p) (div_nonneg (sq_nonneg (u p)) (hw p).le)
    have heq:(u p)^2/w p*(((n:ℝ)-t)*w p)=((n:ℝ)-t)*(u p)^2:=by field_simp [ne_of_gt (hw p)]
    rw [heq] at hh
    exact hh
  unfold pairEnergy pairNorm
  simp_rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin]
  rw [←mul_sum]
  unfold pairNorm at hAL
  linarith

theorem pair_super_b5 {n:ℕ}(t:ℝ)(w:PairState n→ℝ)(hw:∀p,0< w p)
    (hrow:∀p,∑k:Fin n,pairWeight (80901700/100000000:ℝ) p k*w (pairFlip p k)≤((n:ℝ)-t)*w p)
    (u:PairState n→ℝ):t*pairNorm u≤ pairEnergy b5 u:=by
  apply pair_super_lower b5 t (by linarith [a5_bounds.1,b5_eq]) w hw _ u
  intro p
  apply le_trans _ (hrow p)
  apply sum_le_sum
  intro k hk
  unfold pairWeight
  split_ifs
  · exact mul_le_mul_of_nonneg_right (by linarith [a5_bounds.2,b5_eq]) (hw _).le
  · exact le_rfl

#print axioms pair_super_b5
end
end Pancake
