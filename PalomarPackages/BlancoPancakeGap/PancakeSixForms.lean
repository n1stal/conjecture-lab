module

public import PancakeSixSingle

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

theorem root_embedTwo6 (r:ZMod 2):root (embedTwo6 r)=root r:=by
  have h:∀r:ZMod 2,r=0∨r=1:=by decide
  rcases h r with h0|h1
  · subst r
    simp
  · subst r
    rw[show embedTwo6 1=3 by decide,root6_three,root_one_two]

theorem six_pure_order_two (r:Fin n→ZMod 6) (hr:r≠0)
    (ht:(fun i=>third6 (r i))=0) (hn:0<n) (u:Perm n→ℂ):
    beta2 n*posNorm u≤posEnergy r u:=by
  let s:Fin n→ZMod 2:=fun i=>parity6 (r i)
  have hmap:r=fun i=>embedTwo6 (s i):=by
    funext i
    have hh:∀r:ZMod 6,third6 r=0→ r=embedTwo6 (parity6 r):=by decide
    exact hh (r i) (congrFun ht i)
  have hs:s≠0:=by
    intro h
    apply hr
    rw[hmap,h]
    funext i
    simp
  have he:sectorLap (fun i=>embedTwo6 (s i)) u=sectorLap s u:=by
    funext p
    unfold sectorLap
    apply sum_congr rfl
    intro k hk
    rw[chargeSum_map,root_embedTwo6]
  have h:=sector_burnt_nonzero s hs hn u
  rw[hmap]
  unfold posEnergy at h ⊢
  rw[he]
  exact h

theorem six_pure_single (r:Fin n→ZMod 6) (x:Fin n) (t:ZMod 3) (ht:t≠0)
    (hr:(fun i=>third6 (r i))=singleCharge x t)
    (hpar:(fun i=>parity6 (r i))+singleCharge x (1:ZMod 2)=0):
    ∃a:ZMod 6,a≠0∧(root a).re=1/2∧r=singleCharge x a :=by
  have hz:∀i:Fin n,i≠x→ r i=0:=by
    intro i hi
    have h3:=congrFun hr i
    have h2:=congrFun hpar i
    simp [singleCharge,hi] at h2 h3
    have hh:∀a:ZMod 6,third6 a=0→ parity6 a=0→a=0:=by decide
    exact hh (r i) h3 h2
  have h3:=congrFun hr x
  have h2:=congrFun hpar x
  simp [singleCharge] at h2 h3
  have hodd:parity6 (r x)≠0:=by
    intro he
    rw[he] at h2
    norm_num at h2
  have hthird:third6 (r x)≠0:=by rw[h3];exact ht
  have hroot:(root (r x)).re=1/2:=by
    rw[root6_decomp,ite_eq_right hthird,rootTwo_re,ite_eq_right hodd]
    norm_num
  refine ⟨r x,?_,hroot,?_⟩
  · intro h
    rw[h] at hthird
    exact hthird (map_zero third6)
  · funext i
    by_cases hi:i=x
    · subst i;simp[singleCharge]
    · simp[singleCharge,hi,hz i hi]

end
end Pancake
