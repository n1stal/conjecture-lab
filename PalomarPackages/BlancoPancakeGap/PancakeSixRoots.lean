module

public import PancakeSparseCharge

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
variable {n:ℕ}

def parity6:ZMod 6→+ZMod 2 := (ZMod.castHom (by decide:2∣6) (ZMod 2)).toAddMonoidHom
def third6:ZMod 6→+ZMod 3 := (ZMod.castHom (by decide:3∣6) (ZMod 3)).toAddMonoidHom
def embedTwo6 : ZMod 2→+ZMod 6 where
  toFun x:=if x=0 then 0 else 3
  map_zero':=rfl
  map_add' x y:=by
    have h:∀x y:ZMod 2,(if x+y=0 then (0:ZMod 6) else 3)=
      (if x=0 then 0 else 3)+(if y=0 then 0 else 3):=by decide
    exact h x y

theorem root6_three : root (3:ZMod 6)=(-1:ℂ) := by
  have hh:(3:ZMod 6)+3=0:=by decide
  have hs:root (3:ZMod 6)*root (3:ZMod 6)=1:=by rw[←root_add,hh,root_zero]
  have hn:root (3:ZMod 6)≠1:=fun h=>(by decide:(3:ZMod 6)≠0) ((root_eq_one_iff _).mp h)
  have hp:(root (3:ZMod 6)-1)*(root (3:ZMod 6)+1)=0:=by linear_combination hs
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hn))

theorem root6_two_re:(root (2:ZMod 6)).re= -1/2 := by
  have hrr:(2:ZMod 6)+2= -2:=by decide
  have hsq:root (2:ZMod 6)*root (2:ZMod 6)=conj (root (2:ZMod 6)):=by rw[←root_add,hrr,root_neg]
  have hcube:root (2:ZMod 6)*root (2:ZMod 6)*root (2:ZMod 6)=1:=by rw[←root_add,←root_add,hrr,neg_add_cancel,root_zero]
  have hn:root (2:ZMod 6)≠1:=fun h=>(by decide:(2:ZMod 6)≠0) ((root_eq_one_iff _).mp h)
  have he:(root (2:ZMod 6)-1)*(root (2:ZMod 6)*root (2:ZMod 6)+root (2:ZMod 6)+1)=0:=by linear_combination hcube
  have hz:root (2:ZMod 6)*root (2:ZMod 6)+root (2:ZMod 6)+1=0:=(mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hn)
  rw[hsq] at hz
  have hh:=congrArg Complex.re hz
  simp at hh
  linarith

theorem root6_four_re:(root (4:ZMod 6)).re= -1/2 := by
  rw[show (4:ZMod 6)= -2 by decide,root_neg]
  simpa using root6_two_re

theorem root6_one_re:(root (1:ZMod 6)).re=1/2 := by
  rw[show (1:ZMod 6)=4+3 by decide,root_add,root6_three,mul_neg,mul_one,neg_re,root6_four_re]
  norm_num

theorem root6_five_re:(root (5:ZMod 6)).re=1/2 := by
  rw[show (5:ZMod 6)= -1 by decide,root_neg]
  simpa using root6_one_re

theorem rootTwo_re (r:ZMod 2):(root r).re=if r=0 then 1 else -1:=by
  have h:∀r:ZMod 2,r=0∨r=1:=by decide
  rcases h r with h0|h1
  · simp[h0]
  · rw[h1,root_one_two_re,ite_eq_right (by decide)]

theorem root6_decomp (r:ZMod 6) :
    (root r).re=(if third6 r=0 then 1 else -1/2)*(root (parity6 r)).re := by
  rw[rootTwo_re]
  have h:∀r:ZMod 6,r=0∨r=1∨r=2∨r=3∨r=4∨r=5:=by decide
  rcases h r with h0|h1|h2|h3|h4|h5
  · rw[h0,root_zero]
    rw[ite_eq_left (by decide:third6 0=0),ite_eq_left (by decide:parity6 0=0)]
    norm_num
  · rw[h1,root6_one_re,ite_eq_right (by decide:third6 1≠0),ite_eq_right (by decide:parity6 1≠0)]
    norm_num
  · rw[h2,root6_two_re,ite_eq_right (by decide:third6 2≠0),ite_eq_left (by decide:parity6 2=0)]
    norm_num
  · rw[h3,root6_three,ite_eq_left (by decide:third6 3=0),ite_eq_right (by decide:parity6 3≠0)]
    norm_num
  · rw[h4,root6_four_re,ite_eq_right (by decide:third6 4≠0),ite_eq_left (by decide:parity6 4=0)]
    norm_num
  · rw[h5,root6_five_re,ite_eq_right (by decide:third6 5≠0),ite_eq_right (by decide:parity6 5≠0)]
    norm_num

theorem root6_abs (r:ZMod 6):|(root r).re|=if third6 r=0 then 1 else 1/2:=by
  rw[root6_decomp,rootTwo_re,abs_mul]
  split_ifs <;> norm_num

theorem weight6_abs (r:Fin n→ZMod 6) (p:Perm n) (k:Fin n):
    |weight r p k|=if chargeSum (fun i=>third6 (r i)) p k=0 then 1 else 1/2:=by
  rw[weight,root6_abs,chargeSum_map]

theorem weight6_signed (r:Fin n→ZMod 6) (p:Perm n) (k:Fin n):
    weight r p k=(if chargeSum (fun i=>third6 (r i)) p k=0 then 1 else -1/2)*
      weight (fun i=>parity6 (r i)) p k := by
  rw[weight,root6_decomp,weight,chargeSum_map,chargeSum_map]

theorem six_non_sparse_lower (r:Fin n→ZMod 6) (hr:(fun i=>third6 (r i))≠0)
    (h1:¬∃ x t,t≠0∧(fun i=>third6 (r i))=singleCharge x t)
    (h2:¬∃ x y t,x≠y∧t≠0∧(fun i=>third6 (r i))=oppositeCharge x y t)
    (u:Perm n→ℂ):posNorm u≤posEnergy r u:=by
  have hp:∀p:Perm n,1≤∑ k:Fin n,((1:ℝ)-|weight r p k|):=by
    intro p
    obtain ⟨k,l,hkl,hk,hl⟩:=two_active_prefix _ hr h1 h2 p
    have hsum : ∑ j∈({k,l}:Finset (Fin n)),(1-|weight r p j|)=1:=by
      rw[sum_insert (by simpa using hkl),sum_singleton,weight6_abs,weight6_abs,ite_eq_right hk,ite_eq_right hl]
      norm_num
    calc
      1 = _ := hsum.symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j hj _=>sub_nonneg.mpr (abs_weight_le_one r p j))
  simpa using sector_bound_of_potential r 1 hp u

theorem six_pair_lower (r:Fin n→ZMod 6) (x y:Fin n) (hxy:x≠y) (t:ZMod 3) (ht:t≠0)
    (hr:(fun i=>third6 (r i))=oppositeCharge x y t) (u:Perm n→ℂ):
    pairEnergy (1/2) (aggNorm (pairProject x y hxy) u)≤posEnergy r u:=by
  apply sector_pair_abs_bound r x y hxy (1/2) (by norm_num)
  intro p k
  rw[weight6_abs,hr]
  unfold pairWeight
  obtain ⟨hc,hn⟩:=opposite_cross x y hxy t p k
  split_ifs with h h'
  · exfalso; rcases hc h' with hh|hh <;> simp_all
  · norm_num
  · norm_num
  · norm_num

end
end Pancake
