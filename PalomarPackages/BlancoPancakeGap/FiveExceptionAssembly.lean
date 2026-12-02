module

public import FiveClassPatterns
public import PancakeFiveAssembly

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

def localAllowed5Counts (n A B C D:ℕ):Prop :=
  ¬(A=1 ∧ B=0 ∧ C=0 ∧ D=1) ∧
  ¬(A=0 ∧ B=1 ∧ C=1 ∧ D=0) ∧
  ¬(n≤3 ∧ (A=1 ∧ B=1 ∧ C=0 ∧ D=0)) ∧
  ¬(n≤3 ∧ (A=0 ∧ B=0 ∧ C=1 ∧ D=1)) ∧
  ¬(n≤4 ∧ (A=1 ∧ B=2 ∧ C=0 ∧ D=0)) ∧
  ¬(n≤4 ∧ (A=0 ∧ B=0 ∧ C=2 ∧ D=1)) ∧
  ¬(n≤6 ∧ (A=0 ∧ B=2 ∧ C=1 ∧ D=0)) ∧
  ¬(n≤6 ∧ (A=0 ∧ B=1 ∧ C=2 ∧ D=0)) ∧
  ¬(n≤8 ∧ (A=0 ∧ B=2 ∧ C=2 ∧ D=0))

def localFiveFiniteAllowed {n:ℕ} (r:Fin n→ZMod 5):Prop :=
  localAllowed5Counts n (chargeCount5 r 1) (chargeCount5 r 2) (chargeCount5 r 3) (chargeCount5 r 4)


theorem count5_matches (r:Fin n→ZMod 5):chargeCount r=nzCount5 r:=rfl

theorem chargeTotal_chargeOn' (C:Finset (Fin n)) (t:ZMod 5):
    chargeTotal (chargeOn C t)=(C.card:ZMod 5)*t:=by
  unfold chargeTotal chargeOn
  rw[←sum_filter]
  have h:(univ.filter fun i:Fin n=>i∈C)=C:=by ext i;simp
  rw[h,sum_const,nsmul_eq_mul]

theorem classes_opposite_not_hard (r:Fin n→ZMod 5) (x y:ZMod 5) (hx:x≠0) (hy:y≠0)
    (hxy:x≠y) (hs:x+y=0) (hcx:chargeCount5 r x=1) (hcy:chargeCount5 r y=1)
    (hr:∀i:Fin n,r i=0∨r i=x∨r i=y):
    ¬hardCharge r:=by
  intro hh
  have hset:(univ.filter fun i:Fin n=>r i≠0)=chargeClass r x∪chargeClass r y:=by
    ext i
    simp[chargeClass]
    rcases hr i with h|h|h <;> simp_all [Ne.symm hx,Ne.symm hy]
  have hq:chargeCount r=2:=by
    unfold chargeCount
    rw[hset,card_union_of_disjoint (class_disjoint r x y hxy),class_card,class_card,hcx,hcy]
  have hT:chargeTotal r=0:=by
    have he:=class_rebuild_two r x y hx hy hxy hr
    rw[he]
    have hA:∀a b:Fin n→ZMod 5,chargeTotal (a+b)=chargeTotal a+chargeTotal b:=by
      intro a b
      simp[chargeTotal,Pi.add_apply,sum_add_distrib]
    rw[hA,chargeTotal_chargeOn',chargeTotal_chargeOn',class_card,class_card,hcx,hcy]
    simpa using hs
  unfold hardCharge at hh
  rcases hh with h|⟨h,hne⟩
  · omega
  · exact hne hT

theorem hard_excludes_14 (r:Fin n→ZMod 5) (hr:hardCharge r):
    ¬(chargeCount5 r 1=1∧chargeCount5 r 2=0∧chargeCount5 r 3=0∧chargeCount5 r 4=1):=by
  rintro ⟨h1,h2,h3,h4⟩
  apply classes_opposite_not_hard r 1 4 (by decide) (by decide) (by decide) (by decide) h1 h4 _ hr
  intro i
  have H:∀z:ZMod 5,z=0∨z=1∨z=2∨z=3∨z=4:=by decide
  have hb:=class_empty_avoid r 2 h2 i
  have hc:=class_empty_avoid r 3 h3 i
  rcases H (r i) with h|h|h|h|h <;> simp_all

theorem hard_excludes_23 (r:Fin n→ZMod 5) (hr:hardCharge r):
    ¬(chargeCount5 r 1=0∧chargeCount5 r 2=1∧chargeCount5 r 3=1∧chargeCount5 r 4=0):=by
  rintro ⟨h1,h2,h3,h4⟩
  apply classes_opposite_not_hard r 2 3 (by decide) (by decide) (by decide) (by decide) h2 h3 _ hr
  intro i
  have H:∀z:ZMod 5,z=0∨z=1∨z=2∨z=3∨z=4:=by decide
  have ha:=class_empty_avoid r 1 h1 i
  have hd:=class_empty_avoid r 4 h4 i
  rcases H (r i) with h|h|h|h|h <;> simp_all

theorem hard_allowed_large_local (r:Fin n→ZMod 5) (hr:hardCharge r) (hn:9≤n):
    localFiveFiniteAllowed r:=by
  unfold localFiveFiniteAllowed localAllowed5Counts
  refine ⟨hard_excludes_14 r hr,hard_excludes_23 r hr,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    intro h <;> omega

theorem hard_exception_signed_local (hn:2≤n) (r:Fin n→ZMod 5) (hr:hardCharge r)
    (h:¬localFiveFiniteAllowed r) (hS:signedManyBound n) (u:Perm n→ℂ):
    beta5 n*posNorm u≤posEnergy r u:=by
  have hN:0≤posNorm u:=by rw[posNorm_eq_normSq];exact sum_nonneg fun _ _=>Complex.normSq_nonneg _
  have hB:beta5 n≤1:=(beta5_lt_one n hn).le
  have hbase : posNorm u≤posEnergy r u→beta5 n*posNorm u≤posEnergy r u:=fun h=>by
    exact le_trans (by simpa using mul_le_mul_of_nonneg_right hB hN) h
  have hB93 (h4:n≤4):beta5 n≤93/100:=by
    have ht:=beta5_upper_table n hn (by omega)
    interval_cases n <;> norm_num[betaUpperN] at ht ⊢ <;> linarith
  let A:=chargeCount5 r 1
  let B:=chargeCount5 r 2
  let C:=chargeCount5 r 3
  let D:=chargeCount5 r 4
  have h14:¬(A=1∧B=0∧C=0∧D=1):=hard_excludes_14 r hr
  have h23:¬(A=0∧B=1∧C=1∧D=0):=hard_excludes_23 r hr
  by_cases h12:n≤3∧A=1∧B=1∧C=0∧D=0
  · obtain ⟨hn3,h1,h2,h3,h4⟩:=h12
    exact hbase (small_pair_by_counts r hn hn3 h1 h2 h3 h4 u)
  by_cases h34:n≤3∧A=0∧B=0∧C=1∧D=1
  · obtain ⟨hn3,h1,h2,h3,h4⟩:=h34
    exact hbase (small_pair_conj_by_counts r hn hn3 h1 h2 h3 h4 u)
  by_cases h122:n≤4∧A=1∧B=2∧C=0∧D=0
  · obtain ⟨hn4,h1,h2,h3,h4⟩:=h122
    exact le_trans (mul_le_mul_of_nonneg_right (hB93 hn4) hN) (mixed_pattern_by_counts r h1 h2 h3 h4 hS u)
  by_cases h334:n≤4∧A=0∧B=0∧C=2∧D=1
  · obtain ⟨hn4,h1,h2,h3,h4⟩:=h334
    exact le_trans (mul_le_mul_of_nonneg_right (hB93 hn4) hN) (mixed_conj_pattern_by_counts r h1 h2 h3 h4 hS u)
  by_cases h223:n≤6∧A=0∧B=2∧C=1∧D=0
  · obtain ⟨hn6,h1,h2,h3,h4⟩:=h223
    exact hbase (neg_pattern_by_counts r h1 h4 h2 (by change 1≤C;omega) (by change C≤2;omega) hS u)
  by_cases h233:n≤6∧A=0∧B=1∧C=2∧D=0
  · obtain ⟨hn6,h1,h2,h3,h4⟩:=h233
    exact hbase (neg_conj_pattern_by_counts r h1 h4 h3 (by change 1≤B;omega) (by change B≤2;omega) hS u)
  by_cases h2233:n≤8∧A=0∧B=2∧C=2∧D=0
  · obtain ⟨hn8,h1,h2,h3,h4⟩:=h2233
    exact hbase (neg_pattern_by_counts r h1 h4 h2 (by change 1≤C;omega) (by change C≤2;omega) hS u)
  exact False.elim (h ⟨h14,h23,h12,h34,h122,h334,h223,h233,h2233⟩)


end
end Pancake
