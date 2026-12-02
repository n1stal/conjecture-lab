module

public import PositivePairModel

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
set_option maxHeartbeats 1500000

def gapCenter {n:ℕ}(p:PairState n):PairState n :=
  mkPair n 0 (pairGap p) (by have h:=pair_lt p;unfold pairGap;omega)
    (by have h:=p.b.isLt;unfold pairGap;omega)

def crossCenter {n:ℕ}(p:PairState n):PairState n :=
  mkPair n 0 p.b.val (by have h:=pair_lt p;omega) p.b.isLt

theorem pairFlip_same_center {n:ℕ}(p:PairState n):
    pairFlip p p.b=gapCenter p:=by
  obtain ⟨ha,hb⟩:=pairFlip_both p p.b le_rfl
  apply pair_ext
  · change (pairFlip p p.b).a.val=0
    omega
  · exact hb

theorem pairFlip_cross_center {n:ℕ}(p:PairState n):
    pairFlip p p.a=crossCenter p:=by
  obtain ⟨ha,hb⟩:=pairFlip_cross p p.a ⟨le_rfl,pair_lt p⟩
  apply pair_ext
  · change (pairFlip p p.a).a.val=0
    omega
  · exact hb

def PairArc (n:ℕ):=PairState n×Fin n
noncomputable instance (n:ℕ):Fintype (PairArc n):=inferInstanceAs (Fintype (PairState n×Fin n))
noncomputable instance (n:ℕ):DecidableEq (PairArc n):=Classical.decEq _

def revArc {n:ℕ}(z:PairArc n):PairArc n:=(pairFlip z.1 z.2,z.2)

theorem revArc_involutive {n:ℕ}:Function.Involutive (@revArc n):=by
  intro z
  apply Prod.ext
  · exact pairFlip_involutive _ _
  · rfl

def arcEnergy {n:ℕ}(c:ℝ)(v:PairState n→ℝ)(z:PairArc n):ℝ :=
  pairWeight c z.1 z.2*(v z.1-v (pairFlip z.1 z.2))^2

theorem arcEnergy_nonneg {n:ℕ}(c:ℝ)(hc:0≤ c)(v:PairState n→ℝ)(z:PairArc n):
    0≤ arcEnergy c v z:=mul_nonneg (pairWeight_nonneg c hc _ _) (sq_nonneg _)

theorem arcEnergy_rev {n:ℕ}(c:ℝ)(v:PairState n→ℝ)(z:PairArc n):
    arcEnergy c v (revArc z)=arcEnergy c v z:=by
  unfold arcEnergy revArc
  dsimp
  have hi:pairFlip (pairFlip z.1 z.2) z.2=z.1:=pairFlip_involutive z.2 z.1
  rw [pairWeight_flip,hi]
  ring

def chosenArcs {n:ℕ}:Finset (PairArc n) :=
  univ.filter (fun z=>0< z.1.a.val ∧ (z.2=z.1.a ∨ z.2=z.1.b))

theorem chosen_rev_disjoint {n:ℕ}:Disjoint (@chosenArcs n) ((@chosenArcs n).image revArc):=by
  rw [disjoint_left]
  intro z hz hz'
  obtain ⟨w,hw,rfl⟩:=mem_image.mp hz'
  have hh:0< w.1.a.val ∧ (w.2=w.1.a∨w.2=w.1.b):=(mem_filter.mp hw).2
  have hza:0<(revArc w).1.a.val:=(mem_filter.mp hz).2.1
  rcases hh.2 with h|h
  · have hx:=congrArg PairState.a (pairFlip_cross_center w.1)
    change 0<(pairFlip w.1 w.2).a.val at hza
    rw [h,pairFlip_cross_center] at hza
    exact Nat.lt_irrefl 0 hza
  · change 0<(pairFlip w.1 w.2).a.val at hza
    rw [h,pairFlip_same_center] at hza
    exact Nat.lt_irrefl 0 hza

theorem sum_chosen_le_half {n:ℕ}(c:ℝ)(hc:0≤ c)(v:PairState n→ℝ):
    ∑z∈(@chosenArcs n),arcEnergy c v z≤
      (1/2:ℝ)*∑p:PairState n,∑k:Fin n,arcEnergy c v (p,k):=by
  have hsum:∑z∈(@chosenArcs n).image revArc,arcEnergy c v z =
      ∑z∈(@chosenArcs n),arcEnergy c v z:=by
    rw [sum_image (fun x _ y _ h=>revArc_involutive.injective h)]
    simp_rw [arcEnergy_rev]
  have hdis:Disjoint (@chosenArcs n) ((@chosenArcs n).image revArc):=chosen_rev_disjoint
  have hle:∑z∈(@chosenArcs n)∪((@chosenArcs n).image revArc),arcEnergy c v z≤
      ∑z:PairArc n,arcEnergy c v z:=by
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro z _ _
    exact arcEnergy_nonneg c hc _ _
  rw [sum_union hdis,hsum] at hle
  have hprod:(∑z:PairArc n,arcEnergy c v z)=∑p:PairState n,∑k:Fin n,arcEnergy c v (p,k):=
    Fintype.sum_prod_type _
  rw [hprod] at hle
  linarith

def starSame {n:ℕ}(v:PairState n→ℝ):ℝ :=
  ∑p:PairState n,if 0< p.a.val then (v p-v (gapCenter p))^2 else 0

def starCross {n:ℕ}(c:ℝ)(v:PairState n→ℝ):ℝ :=
  ∑p:PairState n,if 0< p.a.val then c*(v p-v (crossCenter p))^2 else 0

theorem chosen_sum {n:ℕ}(c:ℝ)(v:PairState n→ℝ):
    ∑z∈(@chosenArcs n),arcEnergy c v z=starSame v+ starCross c v:=by
  unfold chosenArcs starSame starCross
  rw [sum_filter]
  have hprod:(∑z:PairArc n,if 0< z.1.a.val ∧ (z.2=z.1.a∨z.2=z.1.b) then arcEnergy c v z else 0)=
      ∑p:PairState n,∑k:Fin n,if 0< p.a.val∧(k=p.a∨k=p.b) then arcEnergy c v (p,k) else 0:=
    Fintype.sum_prod_type _
  rw [hprod,←sum_add_distrib]
  apply sum_congr rfl
  intro p _
  by_cases hp:0< p.a.val
  · rw [ite_eq_left hp,ite_eq_left hp]
    have hab:p.a≠p.b:=fun h=>by have hlt:=pair_lt p;rw [h] at hlt;omega
    have hsplit (k:Fin n):
      (if 0< p.a.val∧(k=p.a∨k=p.b) then arcEnergy c v (p,k) else 0)=
        (if k=p.a then arcEnergy c v (p,k) else 0)+(if k=p.b then arcEnergy c v (p,k) else 0):=by
      by_cases ha:k=p.a <;> by_cases hb:k=p.b
      · exact (hab (ha.symm.trans hb)).elim
      · simp [hp,ha,hab]
      · simp [hp,hb,Ne.symm hab]
      · simp [hp,ha,hb]
    simp_rw [hsplit,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
    have hcross:pairCross p p.a:=⟨le_rfl,pair_lt p⟩
    have hsame:¬pairCross p p.b:=by unfold pairCross;omega
    unfold arcEnergy
    dsimp
    rw [pairWeight,ite_eq_left hcross,pairWeight,ite_eq_right hsame,
      pairFlip_cross_center,pairFlip_same_center,one_mul]
    ring
  · simp [hp]

theorem pair_star_lower {n:ℕ}(c:ℝ)(hc:0≤ c)(v:PairState n→ℝ):
    (∑p:PairState n,(1-c)*(pairGap p:ℝ)*(v p)^2)+ starSame v+ starCross c v≤ pairEnergy c v:=by
  have hh:=sum_chosen_le_half c hc v
  rw [chosen_sum] at hh
  rw [pair_form_identity]
  change _≤(∑p:PairState n,(1-c)*(pairGap p:ℝ)*(v p)^2)+
    (1/2:ℝ)*∑p:PairState n,∑k:Fin n,arcEnergy c v (p,k)
  linarith

def adjCross {n:ℕ}(c:ℝ)(v:PairState n→ℝ):ℝ :=
  ∑p:PairState n,if 0< p.a.val∧pairGap p=1 then c*(v p-v (crossCenter p))^2 else 0

theorem adjCross_le_starCross {n:ℕ}(c:ℝ)(hc:0≤ c)(v:PairState n→ℝ):
    adjCross c v≤ starCross c v:=by
  unfold adjCross starCross
  apply sum_le_sum
  intro p _
  by_cases h:0< p.a.val
  · rw [ite_eq_left h]
    split_ifs
    · exact le_rfl
    · positivity
  · simp [h]

theorem pair_adjstar_lower {n:ℕ}(c:ℝ)(hc:0≤ c)(v:PairState n→ℝ):
    (∑p:PairState n,(1-c)*(pairGap p:ℝ)*(v p)^2)+ starSame v+ adjCross c v≤ pairEnergy c v:=by
  linarith [adjCross_le_starCross c hc v,pair_star_lower c hc v]

#print axioms pair_star_lower
end
end Pancake
