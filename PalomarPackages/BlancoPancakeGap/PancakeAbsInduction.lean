module

public import PancakeAbsCompression
public import PancakeAbsCount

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
attribute [local instance] Classical.propDecidable

def chargeTotal (r:Fin n→ZMod m):ZMod m:=∑i,r i

def hardCharge (r:Fin n→ZMod m):Prop:=
  3≤chargeCount r∨(chargeCount r=2∧chargeTotal r≠0)

theorem chargeTotal_remove (r:Fin (n+1)→ZMod m) (y:Fin (n+1)):
    chargeTotal r=r y+chargeTotal (removeCharge r y):=by
  unfold chargeTotal
  rw[sum_skip _ y]
  rfl

theorem chargeTotal_merge (r:Fin (n+1)→ZMod m) (x y:Fin (n+1)) (hxy:x≠y):
    chargeTotal (mergeCharge r x y hxy)=chargeTotal r:=by
  unfold chargeTotal mergeCharge
  simp only[Pi.add_apply,sum_add_distrib]
  have h:(∑i:Fin n,singleCharge (unskip y x hxy) (r y) i)=r y:=by simp[singleCharge]
  rw[h,add_comm]
  exact (chargeTotal_remove r y).symm

theorem hard_merge (r:Fin (n+1)→ZMod m) (hr:hardCharge r) (x y:Fin (n+1)) (hxy:x≠y)
    (h:r x=0∨r y=0):hardCharge (mergeCharge r x y hxy):=by
  unfold hardCharge at *
  rw[merge_preserves_count r x y hxy h,chargeTotal_merge]
  exact hr

theorem hard_remove (r:Fin (n+1)→ZMod m) (hr:hardCharge r) (y:Fin (n+1)) (h:r y=0):
    hardCharge (removeCharge r y):=by
  unfold hardCharge at *
  rw[remove_preserves_count r y h]
  have ht:=chargeTotal_remove r y
  rw[h,zero_add] at ht
  rwa[←ht]

theorem chargeCount_zero_total (r:Fin n→ZMod m) (h:chargeCount r=0):chargeTotal r=0:=by
  have hE:(univ.filter fun i:Fin n=>r i≠0)=∅:=card_eq_zero.mp h
  unfold chargeTotal
  apply sum_eq_zero
  intro i hi
  by_contra hz
  have hm:i∈univ.filter fun i:Fin n=>r i≠0:=mem_filter.mpr ⟨mem_univ _,hz⟩
  rw[hE] at hm
  simpa using hm

theorem hard_merge_nonempty (r:Fin (n+1)→ZMod m) (hr:hardCharge r) (x y:Fin (n+1)) (hxy:x≠y):
    0<chargeCount (mergeCharge r x y hxy):=by
  rcases hr with h|⟨h,hq⟩
  · have hb:=(merge_count_bounds r x y hxy).2
    omega
  · by_contra hz
    have ht:=chargeCount_zero_total _ (by omega:chargeCount (mergeCharge r x y hxy)=0)
    rw[chargeTotal_merge] at ht
    exact hq ht

theorem hard_remove_nonempty (r:Fin (n+1)→ZMod m) (hr:hardCharge r) (y:Fin (n+1)):
    0<chargeCount (removeCharge r y):=by
  rcases hr with h|⟨h,hq⟩ <;> have hb:=(remove_count_bounds r y).2 <;> omega

theorem abs_bond_step (r:Fin (n+1)→ZMod m) (hr:hardCharge r) (hM:chargeCount r≤4)
    (A G T:ℝ) (hGA:G≤A) (hN:0<n)
    (hgood:∀s:Fin n→ZMod m,hardCharge s→∀v:Perm n→ℝ,A*absPosNorm v≤absPosEnergy s v)
    (hany:∀s:Fin n→ZMod m,0<chargeCount s→∀v:Perm n→ℝ,G*absPosNorm v≤absPosEnergy s v)
    (hratio:(n:ℝ)*T≤(n+1:ℝ)*A-4*(A-G)):
    ∀v:Perm (n+1)→ℝ,T*absPosNorm v≤absPosEnergy r v:=by
  intro v
  let f:Deck 2 (n+1)→ℂ:=fun g=>v g.pos
  have hb (B:Bond (n+1)):
      G*fiberNorm B f≤absDeckFiberEnergy r B f:=by
    by_cases hh:Nonempty (BondFiber B)
    · obtain ⟨g⟩:=hh
      rcases bond_has_shape B g.1 g.2 with ⟨x,y,hxy,a,b,hB⟩|⟨y,a,hB⟩
      · subst B
        exact absPairFiber_lower r x y hxy a b f G (hany _ (hard_merge_nonempty r hr x y hxy))
      · subst B
        exact absTailFiber_lower r y a f G (hany _ (hard_remove_nonempty r hr y))
    · haveI:IsEmpty (BondFiber B):=not_nonempty_iff.mp hh
      simp[fiberNorm,absDeckFiberEnergy]
  have hg (B:Bond (n+1)) (h:¬badChargeBond r B):
      A*fiberNorm B f≤absDeckFiberEnergy r B f:=by
    by_cases hh:Nonempty (BondFiber B)
    · obtain ⟨g⟩:=hh
      rcases bond_has_shape B g.1 g.2 with ⟨x,y,hxy,a,b,hB⟩|⟨y,a,hB⟩
      · subst B
        rw[badCharge_pair] at h
        have hs:r x=0∨r y=0:=by by_contra hh;push Not at hh;exact h hh
        exact absPairFiber_lower r x y hxy a b f A (hgood _ (hard_merge r hr x y hxy hs))
      · subst B
        rw[badCharge_tail] at h
        exact absTailFiber_lower r y a f A (hgood _ (hard_remove r hr y (not_ne_iff.mp h)))
    · haveI:IsEmpty (BondFiber B):=not_nonempty_iff.mp hh
      simp[fiberNorm,absDeckFiberEnergy]
  have hL (B:Bond (n+1)):
      A*fiberNorm B f-(A-G)*(if badChargeBond r B then fiberNorm B f else 0)≤absDeckFiberEnergy r B f:=by
    by_cases h:badChargeBond r B
    · rw[ite_eq_left h]
      nlinarith [hb B]
    · simpa[h] using hg B h
  have hS:=sum_le_sum (fun B:Bond (n+1)=>fun (_:B∈univ)=>hL B)
  rw[sum_sub_distrib,←mul_sum,←mul_sum,sum_fiberNorm,sum_absDeckFiber_energy] at hS
  have hN0:0≤allNorm f:=sum_nonneg fun _ _=>Complex.normSq_nonneg _
  have hM':(chargeCount r:ℝ)≤4:=by exact_mod_cast hM
  have hbad:=le_trans (sum_badCharge_fiberNorm r f) (mul_le_mul_of_nonneg_right hM' hN0)
  have hbad':=(mul_le_mul_of_nonneg_left hbad (sub_nonneg.mpr hGA))
  have hT:=mul_le_mul_of_nonneg_right hratio hN0
  have hfinal:(n:ℝ)*(T*allNorm f)≤(n:ℝ)*absDeckEnergy r f:=by nlinarith
  have hnP:0<(n:ℝ):=by exact_mod_cast hN
  have hf:T*allNorm f≤absDeckEnergy r f:=by
    by_contra h
    exact not_lt_of_ge hfinal (mul_lt_mul_of_pos_left (lt_of_not_ge h) hnP)
  unfold f at hf
  rw[absDeck_norm_lift,absDeck_pos_lift] at hf
  by_contra h
  have hh:=mul_lt_mul_of_pos_left (lt_of_not_ge h) (pow_pos (by norm_num:(0:ℝ)<2) (n+1))
  nlinarith

theorem abs_bond_step_many (r:Fin (n+1)→ZMod m) (hr:5≤chargeCount r)
    (A T:ℝ) (hN:0<n)
    (hgood:∀s:Fin n→ZMod m,hardCharge s→∀v:Perm n→ℝ,A*absPosNorm v≤absPosEnergy s v)
    (hratio:(n:ℝ)*T≤(n+1:ℝ)*A):
    ∀v:Perm (n+1)→ℝ,T*absPosNorm v≤absPosEnergy r v:=by
  intro v
  let f:Deck 2 (n+1)→ℂ:=fun g=>v g.pos
  have hL (B:Bond (n+1)):A*fiberNorm B f≤absDeckFiberEnergy r B f:=by
    by_cases hh:Nonempty (BondFiber B)
    · obtain ⟨g⟩:=hh
      rcases bond_has_shape B g.1 g.2 with ⟨x,y,hxy,a,b,hB⟩|⟨y,a,hB⟩
      · subst B
        have hm:=(merge_count_bounds r x y hxy).2
        exact absPairFiber_lower r x y hxy a b f A (hgood _ (Or.inl (by omega)))
      · subst B
        have hm:=(remove_count_bounds r y).2
        exact absTailFiber_lower r y a f A (hgood _ (Or.inl (by omega)))
    · haveI:IsEmpty (BondFiber B):=not_nonempty_iff.mp hh
      simp[fiberNorm,absDeckFiberEnergy]
  have hS:=sum_le_sum (fun B:Bond (n+1)=>fun (_:B∈univ)=>hL B)
  rw[←mul_sum,sum_fiberNorm,sum_absDeckFiber_energy] at hS
  have hN0:0≤allNorm f:=sum_nonneg fun _ _=>Complex.normSq_nonneg _
  have hT:=mul_le_mul_of_nonneg_right hratio hN0
  have hfinal:(n:ℝ)*(T*allNorm f)≤(n:ℝ)*absDeckEnergy r f:=by nlinarith
  have hnP:0<(n:ℝ):=by exact_mod_cast hN
  have hf:T*allNorm f≤absDeckEnergy r f:=by
    by_contra h
    exact not_lt_of_ge hfinal (mul_lt_mul_of_pos_left (lt_of_not_ge h) hnP)
  unfold f at hf
  rw[absDeck_norm_lift,absDeck_pos_lift] at hf
  by_contra h
  have hh:=mul_lt_mul_of_pos_left (lt_of_not_ge h) (pow_pos (by norm_num:(0:ℝ)<2) (n+1))
  nlinarith

end
end Pancake
