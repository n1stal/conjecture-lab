module

public import PancakeSignedMix
public import PancakeTouchCount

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
variable {n m:ℕ} [NeZero m]

def chargeOn (C:Finset (Fin n)) (t:ZMod m):Fin n→ZMod m:=fun i=>if i∈C then t else 0

theorem chargeSum_chargeOn (C:Finset (Fin n)) (t:ZMod m) (p:Perm n) (k:Fin n):
    chargeSum (chargeOn C t) p k=(touchCount C p k:ZMod m)*t:=by
  unfold chargeSum chargeOn touchCount touchSet
  have he:(univ.filter (fun i:Fin n=>(p i).val≤k.val∧i∈C))=C.filter (fun i=>(p i).val≤k.val):=by
    ext i
    simp[and_comm]
  simp_rw[←ite_and]
  rw[←sum_filter,he,sum_const,nsmul_eq_mul]

theorem touchCount_union (C D:Finset (Fin n)) (h:Disjoint C D) (p:Perm n) (k:Fin n):
    touchCount (C∪D) p k=touchCount C p k+touchCount D p k:=by
  unfold touchCount touchSet
  rw[filter_union,card_union_of_disjoint]
  exact disjoint_filter_filter h

theorem chargedSet_chargeOn (C:Finset (Fin n)):chargedSet (chargeOn C (1:ZMod 2))=C:=by
  ext i
  by_cases h:i∈C <;> simp[chargedSet,chargeOn,h]

theorem twoCount_lookup (i j:ℕ) (hi:i≤2) (hj:j≤2):
    (root ((i:ZMod 5)*2+(j:ZMod 5)*3)).re =
      if (i+j)%2=1 then -b5 else if (i:ZMod 5)*2+(j:ZMod 5)*3=0 then 1 else a5:=by
  interval_cases i <;> interval_cases j <;>
    norm_num [root5_one_re,root5_two_re,root5_three_re,root5_four_re] <;>
    simp [show (6:ZMod 5)=1 by decide,show (5:ZMod 5)=0 by decide,show (8:ZMod 5)=3 by decide,
      show (7:ZMod 5)=2 by decide,show (10:ZMod 5)=0 by decide,show (4:ZMod 5)≠0 by decide,
      show (1:ZMod 5)≠0 by decide,root5_one_re,root5_two_re,root5_three_re]

theorem twoCount_parity (i j:ℕ) (hi:i≤2) (hj:j≤2):
    (root ((i+j:ℕ):ZMod 2)).re=if (i+j)%2=1 then -1 else 1:=by
  interval_cases i <;> interval_cases j <;> norm_num [root_one_two_re] <;>
    simp [show (2:ZMod 2)=0 by decide, show (3:ZMod 2)=1 by decide,show (4:ZMod 2)=0 by decide,root_one_two_re]

def negPattern (C D:Finset (Fin n)):Fin n→ZMod 5:=chargeOn C 2+chargeOn D 3

theorem negPattern_residual (C D:Finset (Fin n)) (hC:C.card≤2) (hD:D.card≤2)
    (hCD:Disjoint C D) (p:Perm n) (k:Fin n):
    let α:ℝ:=65/100
    (0≤1-α-|residualWeight (negPattern C D) (chargeOn (C∪D) (1:ZMod 2)) α p k|) ∧
    (touchCount (C∪D) p k%2=1→
      1-α-|residualWeight (negPattern C D) (chargeOn (C∪D) (1:ZMod 2)) α p k| =1-b5):=by
  dsimp
  let i:=touchCount C p k
  let j:=touchCount D p k
  have hi:i≤2:=(card_filter_le _ _).trans hC
  have hj:j≤2:=(card_filter_le _ _).trans hD
  unfold residualWeight weight negPattern
  rw[chargeSum_add,chargeSum_chargeOn,chargeSum_chargeOn,chargeSum_chargeOn,mul_one,touchCount_union C D hCD]
  change (0≤1-65/100-|((root ((i:ZMod 5)*2+(j:ZMod 5)*3)).re-65/100*(root ((i+j:ℕ):ZMod 2)).re)|) ∧
    ((i+j)%2=1→1-65/100-|((root ((i:ZMod 5)*2+(j:ZMod 5)*3)).re-65/100*(root ((i+j:ℕ):ZMod 2)).re)| =1-b5)
  rw[twoCount_lookup i j hi hj,twoCount_parity i j hi hj]
  by_cases h:(i+j)%2=1
  · rw[ite_eq_left h,ite_eq_left h]
    have hb:b5>65/100:=by linarith[b5_eq,a5_bounds.1]
    rw[show -b5-(65/100)*( -1)=-(b5-65/100) by ring,abs_neg,abs_of_pos (by linarith)]
    constructor
    · linarith[b5_eq,a5_bounds.2]
    · intro;linarith[b5_eq,a5_bounds.2]
  · rw[ite_eq_right h,ite_eq_right h]
    constructor
    · split_ifs
      · norm_num
      · rw[mul_one,abs_of_neg (by linarith[a5_bounds.2])]
        linarith[a5_bounds.1]
    · intro he
      exact False.elim (h he)

theorem negPattern_lower (C D:Finset (Fin n)) (hC:C.card=2) (hD:1≤D.card) (hD2:D.card≤2)
    (hCD:Disjoint C D)
    (hS:∀s:Fin n→ZMod 2,2≤(chargedSet s).card→∀u:Perm n→ℂ,posNorm u≤posEnergy s u)
    (u:Perm n→ℂ):posNorm u≤posEnergy (negPattern C D) u:=by
  let s:=chargeOn (C∪D) (1:ZMod 2)
  have hsc:(chargedSet s).card=C.card+D.card:=by unfold s;rw[chargedSet_chargeOn,card_union_of_disjoint hCD]
  have hs:∀u:Perm n→ℂ,(1:ℝ)*posNorm u≤posEnergy s u:=by
    intro u
    simpa using hS s (by omega) u
  have hh:=signed_mix_lower_of_row (negPattern C D) s (65/100) 1 (2*(1-b5)) (by norm_num) hs (by
    intro p
    have hcard:3≤(C∪D).card:=by rw[card_union_of_disjoint hCD];omega
    obtain ⟨k,hk⟩:=touchCount_exists (C∪D) p 1 (by decide) (by omega)
    obtain ⟨l,hl⟩:=touchCount_exists (C∪D) p 3 (by decide) hcard
    have hne:k≠l:=by intro h;rw[h,hl] at hk;omega
    have hK:1-65/100-|residualWeight (negPattern C D) s (65/100) p k| =1-b5:=
      (negPattern_residual C D hC.le hD2 hCD p k).2 (by rw[hk])
    have hL:1-65/100-|residualWeight (negPattern C D) s (65/100) p l| =1-b5:=
      (negPattern_residual C D hC.le hD2 hCD p l).2 (by rw[hl])
    calc
      2*(1-b5)=∑j∈({k,l}:Finset (Fin n)),(1-65/100-|residualWeight (negPattern C D) s (65/100) p j|):=by
        rw[sum_insert (by simpa using hne),sum_singleton,hK,hL]
        ring
      _≤_:=sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _=>(negPattern_residual C D hC.le hD2 hCD p j).1)) u
  have hN:0≤posNorm u:=by rw[posNorm_eq_normSq];exact sum_nonneg fun _ _=>Complex.normSq_nonneg _
  have hc:(1:ℝ)≤65/100+2*(1-b5):=by linarith[b5_eq,a5_bounds.2]
  exact le_trans (by simpa using mul_le_mul_of_nonneg_right hc hN) hh

end
end Pancake
