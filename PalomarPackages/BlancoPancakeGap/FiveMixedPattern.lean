module

public import FiveNegPatterns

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
open scoped BigOperators ComplexConjugate
open Finset Complex
noncomputable section
variable {n:ℕ}
set_option maxHeartbeats 400000

def mixedPattern (C D:Finset (Fin n)):Fin n→ZMod 5:=chargeOn C 1+chargeOn D 2

theorem mixedCount_lookup (i j:ℕ) (hi:i≤1) (hj:j≤2):
    (root ((i:ZMod 5)*1+(j:ZMod 5)*2)).re =
      if j%2=1 then -b5 else if (i:ZMod 5)+(j:ZMod 5)*2=0 then 1 else a5:=by
  interval_cases i <;> interval_cases j <;>
    norm_num [root5_one_re,root5_two_re,root5_three_re,root5_four_re] <;>
    simp [show (5:ZMod 5)=0 by decide,show (1:ZMod 5)≠0 by decide,show (4:ZMod 5)≠0 by decide]

theorem mixedCount_nonzero (i j:ℕ) (hi:i≤1) (hj:j≤2) (h:i+j=1∨i+j=2):
    (i:ZMod 5)+(j:ZMod 5)*2≠0:=by
  interval_cases i <;> interval_cases j <;> norm_num at * <;> decide

theorem mixed_residual_counts (i j:ℕ) (hi:i≤1) (hj:j≤2):
    let r:ℝ:=1-55/100-|((root ((i:ZMod 5)*1+(j:ZMod 5)*2)).re-55/100*(root (j:ZMod 2)).re)|
    0≤r∧((i+j=1∨i+j=2)→1-b5≤r):=by
  dsimp
  have hp:(root (j:ZMod 2)).re=if j%2=1 then -1 else 1:=by simpa using twoCount_parity 0 j (by decide) hj
  rw[mixedCount_lookup i j hi hj,hp]
  by_cases h:j%2=1
  · rw[ite_eq_left h,ite_eq_left h]
    have hb:b5>55/100:=by linarith[b5_eq,a5_bounds.1]
    rw[show -b5-(55/100)*(-1)= -(b5-55/100) by ring,abs_neg,abs_of_pos (by linarith)]
    constructor
    · linarith[b5_eq,a5_bounds.2]
    · intro;linarith[b5_eq,a5_bounds.2]
  · rw[ite_eq_right h,ite_eq_right h]
    by_cases hz:(i:ZMod 5)+(j:ZMod 5)*2=0
    · rw[ite_eq_left hz]
      constructor
      · norm_num
      · intro h
        exact False.elim (mixedCount_nonzero i j hi hj h hz)
    · rw[ite_eq_right hz,mul_one,abs_of_neg (by linarith[a5_bounds.2])]
      constructor
      · linarith[b5_eq,a5_bounds.1]
      · intro;linarith[b5_eq,a5_bounds.1]

theorem mixedPattern_residual (C D:Finset (Fin n)) (hC:C.card≤1) (hD:D.card≤2)
    (hCD:Disjoint C D) (p:Perm n) (k:Fin n):
    let α:ℝ:=55/100
    (0≤1-α-|residualWeight (mixedPattern C D) (chargeOn D (1:ZMod 2)) α p k|)∧
    ((touchCount (C∪D) p k=1∨touchCount (C∪D) p k=2)→
      1-b5≤1-α-|residualWeight (mixedPattern C D) (chargeOn D (1:ZMod 2)) α p k|):=by
  dsimp
  have hi:touchCount C p k≤1:=(card_filter_le _ _).trans hC
  have hj:touchCount D p k≤2:=(card_filter_le _ _).trans hD
  unfold residualWeight weight mixedPattern
  rw[chargeSum_add,chargeSum_chargeOn,chargeSum_chargeOn,chargeSum_chargeOn,mul_one,touchCount_union C D hCD]
  simpa only[mul_one] using mixed_residual_counts (touchCount C p k) (touchCount D p k) hi hj

theorem mixedPattern_lower (C D:Finset (Fin n)) (hC:C.card=1) (hD:D.card=2)
    (hCD:Disjoint C D)
    (hS:∀s:Fin n→ZMod 2,2≤(chargedSet s).card→∀u:Perm n→ℂ,posNorm u≤posEnergy s u)
    (u:Perm n→ℂ):(93/100:ℝ)*posNorm u≤posEnergy (mixedPattern C D) u:=by
  let s:=chargeOn D (1:ZMod 2)
  have hsc:(chargedSet s).card=2:=by unfold s;rw[chargedSet_chargeOn,hD]
  have hs:∀u:Perm n→ℂ,(1:ℝ)*posNorm u≤posEnergy s u:=fun u=>by simpa using hS s (by omega) u
  have hh:=signed_mix_lower_of_row (mixedPattern C D) s (55/100) 1 (2*(1-b5)) (by norm_num) hs (by
    intro p
    have hcard:(C∪D).card=3:=by rw[card_union_of_disjoint hCD,hC,hD]
    obtain ⟨k,hk⟩:=touchCount_exists (C∪D) p 1 (by decide) (by omega)
    obtain ⟨l,hl⟩:=touchCount_exists (C∪D) p 2 (by decide) (by omega)
    have hne:k≠l:=by intro h;rw[h,hl] at hk;omega
    have hK:= (mixedPattern_residual C D hC.le hD.le hCD p k).2 (Or.inl hk)
    have hL:= (mixedPattern_residual C D hC.le hD.le hCD p l).2 (Or.inr hl)
    calc
      _≤∑j∈({k,l}:Finset (Fin n)),(1-55/100-|residualWeight (mixedPattern C D) s (55/100) p j|):=by
        rw[sum_insert (by simpa using hne),sum_singleton]
        linarith only[hK,hL]
      _≤_:=sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _=>(mixedPattern_residual C D hC.le hD.le hCD p j).1)) u
  have hN:0≤posNorm u:=by rw[posNorm_eq_normSq];exact sum_nonneg fun _ _=>Complex.normSq_nonneg _
  have hc:(93/100:ℝ)≤55/100+2*(1-b5):=by linarith[b5_eq,a5_bounds.2]
  exact le_trans (by simpa using mul_le_mul_of_nonneg_right hc hN) hh

end
end Pancake
