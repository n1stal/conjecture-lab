module

public import FiveMixedPattern
public import FiveSmallPair
public import PancakeChargeNeg
public import ThinPatterns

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

def chargeClass (r:Fin n→ZMod 5) (z:ZMod 5):Finset (Fin n):=univ.filter (fun i=>r i=z)

theorem class_card (r:Fin n→ZMod 5) (z:ZMod 5):(chargeClass r z).card=chargeCount5 r z:=rfl

theorem class_disjoint (r:Fin n→ZMod 5) (a b:ZMod 5) (h:a≠b):Disjoint (chargeClass r a) (chargeClass r b):=by
  rw[Finset.disjoint_left]
  intro i hi hj
  simp[chargeClass] at hi hj
  exact h (hi.symm.trans hj)

theorem class_empty_avoid (r:Fin n→ZMod 5) (z:ZMod 5) (hz:chargeCount5 r z=0) (i:Fin n):r i≠z:=by
  intro h
  have hm:i∈chargeClass r z:=by simp[chargeClass,h]
  have hE:chargeClass r z=∅:=card_eq_zero.mp (by rwa[class_card])
  rw[hE] at hm
  simpa using hm

theorem class_rebuild_two (r:Fin n→ZMod 5) (a b:ZMod 5) (ha:a≠0) (hb:b≠0) (hab:a≠b)
    (hr:∀i:Fin n,r i=0∨r i=a∨r i=b):
    r=chargeOn (chargeClass r a) a+chargeOn (chargeClass r b) b:=by
  funext i
  rcases hr i with h|h|h
  · simp[chargeOn,chargeClass,h,Ne.symm ha,Ne.symm hb]
  · simp[chargeOn,chargeClass,h,hab]
  · simp[chargeOn,chargeClass,h,hab.symm]

theorem chargeOn_neg' (C:Finset (Fin n)) (a:ZMod 5):-(chargeOn C a)=chargeOn C (-a):=by
  funext i
  unfold chargeOn
  by_cases h:i∈C <;> simp[h]

theorem chargeOn_singleton (x:Fin n) (a:ZMod 5):chargeOn {x} a=singleCharge x a:=by
  funext i
  simp[chargeOn,singleCharge]

theorem neg_pattern_by_counts (r:Fin n→ZMod 5) (h1:chargeCount5 r 1=0) (h4:chargeCount5 r 4=0)
    (h2:chargeCount5 r 2=2) (h3:1≤chargeCount5 r 3) (h3':chargeCount5 r 3≤2)
    (hS:∀s:Fin n→ZMod 2,2≤(chargedSet s).card→∀u:Perm n→ℂ,posNorm u≤posEnergy s u)
    (u:Perm n→ℂ):posNorm u≤posEnergy r u:=by
  let C:=chargeClass r 2
  let D:=chargeClass r 3
  have hr:∀i:Fin n,r i=0∨r i=2∨r i=3:=by
    intro i
    have H:∀z:ZMod 5,z=0∨z=1∨z=2∨z=3∨z=4:=by decide
    have hh1:=class_empty_avoid r 1 h1 i
    have hh4:=class_empty_avoid r 4 h4 i
    rcases H (r i) with h|h|h|h|h <;> simp_all
  have he:r=negPattern C D:=class_rebuild_two r 2 3 (by decide) (by decide) (by decide) hr
  rw[he]
  exact negPattern_lower C D (by unfold C;rw[class_card];exact h2) (by unfold D;rw[class_card];exact h3)
    (by unfold D;rw[class_card];exact h3') (class_disjoint r 2 3 (by decide)) hS u

theorem neg_conj_pattern_by_counts (r:Fin n→ZMod 5) (h1:chargeCount5 r 1=0) (h4:chargeCount5 r 4=0)
    (h3:chargeCount5 r 3=2) (h2:1≤chargeCount5 r 2) (h2':chargeCount5 r 2≤2)
    (hS:∀s:Fin n→ZMod 2,2≤(chargedSet s).card→∀u:Perm n→ℂ,posNorm u≤posEnergy s u)
    (u:Perm n→ℂ):posNorm u≤posEnergy r u:=by
  let C:=chargeClass r 3
  let D:=chargeClass r 2
  have hr:∀i:Fin n,r i=0∨r i=3∨r i=2:=by
    intro i
    have H:∀z:ZMod 5,z=0∨z=1∨z=2∨z=3∨z=4:=by decide
    have hh1:=class_empty_avoid r 1 h1 i
    have hh4:=class_empty_avoid r 4 h4 i
    rcases H (r i) with h|h|h|h|h <;> simp_all
  have he:r= -(negPattern C D):=by
    rw[negPattern,neg_add,chargeOn_neg',chargeOn_neg']
    rw[show -(2:ZMod 5)=3 by decide,show -(3:ZMod 5)=2 by decide]
    exact class_rebuild_two r 3 2 (by decide) (by decide) (by decide) hr
  rw[he,posEnergy_charge_neg]
  exact negPattern_lower C D (by unfold C;rw[class_card];exact h3) (by unfold D;rw[class_card];exact h2)
    (by unfold D;rw[class_card];exact h2') (class_disjoint r 3 2 (by decide)) hS u

theorem mixed_pattern_by_counts (r:Fin n→ZMod 5) (h1:chargeCount5 r 1=1) (h2:chargeCount5 r 2=2)
    (h3:chargeCount5 r 3=0) (h4:chargeCount5 r 4=0)
    (hS:∀s:Fin n→ZMod 2,2≤(chargedSet s).card→∀u:Perm n→ℂ,posNorm u≤posEnergy s u)
    (u:Perm n→ℂ):(93/100:ℝ)*posNorm u≤posEnergy r u:=by
  let C:=chargeClass r 1
  let D:=chargeClass r 2
  have hr:∀i:Fin n,r i=0∨r i=1∨r i=2:=by
    intro i
    have H:∀z:ZMod 5,z=0∨z=1∨z=2∨z=3∨z=4:=by decide
    have hh3:=class_empty_avoid r 3 h3 i
    have hh4:=class_empty_avoid r 4 h4 i
    rcases H (r i) with h|h|h|h|h <;> simp_all
  have he:r=mixedPattern C D:=class_rebuild_two r 1 2 (by decide) (by decide) (by decide) hr
  rw[he]
  exact mixedPattern_lower C D (by unfold C;rw[class_card];exact h1) (by unfold D;rw[class_card];exact h2)
    (class_disjoint r 1 2 (by decide)) hS u

theorem mixed_conj_pattern_by_counts (r:Fin n→ZMod 5) (h1:chargeCount5 r 1=0) (h2:chargeCount5 r 2=0)
    (h3:chargeCount5 r 3=2) (h4:chargeCount5 r 4=1)
    (hS:∀s:Fin n→ZMod 2,2≤(chargedSet s).card→∀u:Perm n→ℂ,posNorm u≤posEnergy s u)
    (u:Perm n→ℂ):(93/100:ℝ)*posNorm u≤posEnergy r u:=by
  let C:=chargeClass r 4
  let D:=chargeClass r 3
  have hr:∀i:Fin n,r i=0∨r i=4∨r i=3:=by
    intro i
    have H:∀z:ZMod 5,z=0∨z=1∨z=2∨z=3∨z=4:=by decide
    have hh1:=class_empty_avoid r 1 h1 i
    have hh2:=class_empty_avoid r 2 h2 i
    rcases H (r i) with h|h|h|h|h <;> simp_all
  have he:r= -(mixedPattern C D):=by
    rw[mixedPattern,neg_add,chargeOn_neg',chargeOn_neg']
    rw[show -(1:ZMod 5)=4 by decide,show -(2:ZMod 5)=3 by decide]
    exact class_rebuild_two r 4 3 (by decide) (by decide) (by decide) hr
  rw[he,posEnergy_charge_neg]
  exact mixedPattern_lower C D (by unfold C;rw[class_card];exact h4) (by unfold D;rw[class_card];exact h3)
    (class_disjoint r 4 3 (by decide)) hS u

theorem small_pair_by_counts (r:Fin n→ZMod 5) (hn:2≤n) (hN:n≤3)
    (h1:chargeCount5 r 1=1) (h2:chargeCount5 r 2=1) (h3:chargeCount5 r 3=0) (h4:chargeCount5 r 4=0)
    (u:Perm n→ℂ):posNorm u≤posEnergy r u:=by
  let C:=chargeClass r 1
  let D:=chargeClass r 2
  obtain ⟨x,hx⟩:=card_eq_one.mp (show C.card=1 by unfold C;rw[class_card];exact h1)
  obtain ⟨y,hy⟩:=card_eq_one.mp (show D.card=1 by unfold D;rw[class_card];exact h2)
  have hxy:x≠y:=by
    have hd:=class_disjoint r 1 2 (by decide)
    change Disjoint C D at hd
    rw[hx,hy] at hd
    simpa using hd
  have hr:∀i:Fin n,r i=0∨r i=1∨r i=2:=by
    intro i
    have H:∀z:ZMod 5,z=0∨z=1∨z=2∨z=3∨z=4:=by decide
    have hh3:=class_empty_avoid r 3 h3 i
    have hh4:=class_empty_avoid r 4 h4 i
    rcases H (r i) with h|h|h|h|h <;> simp_all
  have he:r=chargeOn C 1+chargeOn D 2:=class_rebuild_two r 1 2 (by decide) (by decide) (by decide) hr
  rw[he,hx,hy,chargeOn_singleton,chargeOn_singleton]
  exact small_mixed_pair_lower hn hN x y hxy u

theorem small_pair_conj_by_counts (r:Fin n→ZMod 5) (hn:2≤n) (hN:n≤3)
    (h1:chargeCount5 r 1=0) (h2:chargeCount5 r 2=0) (h3:chargeCount5 r 3=1) (h4:chargeCount5 r 4=1)
    (u:Perm n→ℂ):posNorm u≤posEnergy r u:=by
  let C:=chargeClass r 4
  let D:=chargeClass r 3
  obtain ⟨x,hx⟩:=card_eq_one.mp (show C.card=1 by unfold C;rw[class_card];exact h4)
  obtain ⟨y,hy⟩:=card_eq_one.mp (show D.card=1 by unfold D;rw[class_card];exact h3)
  have hxy:x≠y:=by
    have hd:=class_disjoint r 4 3 (by decide)
    change Disjoint C D at hd
    rw[hx,hy] at hd
    simpa using hd
  have hr:∀i:Fin n,r i=0∨r i=4∨r i=3:=by
    intro i
    have H:∀z:ZMod 5,z=0∨z=1∨z=2∨z=3∨z=4:=by decide
    have hh1:=class_empty_avoid r 1 h1 i
    have hh2:=class_empty_avoid r 2 h2 i
    rcases H (r i) with h|h|h|h|h <;> simp_all
  have he:r= -(chargeOn C 1+chargeOn D 2):=by
    rw[neg_add,chargeOn_neg',chargeOn_neg']
    rw[show -(1:ZMod 5)=4 by decide,show -(2:ZMod 5)=3 by decide]
    exact class_rebuild_two r 4 3 (by decide) (by decide) (by decide) hr
  rw[he,posEnergy_charge_neg,hx,hy,chargeOn_singleton,chargeOn_singleton]
  exact small_mixed_pair_lower hn hN x y hxy u

end
end Pancake
