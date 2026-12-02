module

public import PositivePairBounds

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
set_option maxHeartbeats 2000000

def p6 (e:ℝ)(d:ℕ):ℝ:=gapT (1/2) e d/(gapT (1/2) e d+ 3/2)
def w6 (e:ℝ):ℝ:=(1/2:ℝ)/(gapT (1/2) e 2+ 3/2)
def D6 (n:ℕ)(e:ℝ)(d:ℕ):ℝ:=
  if d=2 then gapT (1/2) e d+ 1/2+((n-3:ℕ):ℝ)*(p6 e d+ w6 e/2)
  else gapT (1/2) e d+ 1/2+((n-d-1:ℕ):ℝ)*p6 e d+
    (1/2:ℝ)*(∑j∈Ico 2 d,p6 e j) - w6 e
def q6 (n:ℕ)(e:ℝ)(d:ℕ):ℝ:=(1/4:ℝ)/D6 n e d

def extraCross {n:ℕ}(c:ℝ)(v:PairState n→ℝ):ℝ:=
  ∑d∈Ico 2 n,∑a∈Ico 1 (n-d),c*(pairVal v a d-pairVal v 0 (a+ d))^2

theorem starCross_decomp {n:ℕ}(hn:2≤ n)(c:ℝ)(v:PairState n→ℝ):
    starCross c v=adjCross c v+ extraCross c v:=by
  rw [starCross_coords,sum_gap_split n hn,adjCross_coords,sum_gap_split n hn]
  have hzero:(∑d∈Ico 2 n,∑a∈range (n-d),if 0< a∧d=1 then c*(pairVal v a d-pairVal v 0 (a+ d))^2 else 0)=0:=by
    apply sum_eq_zero
    intro d hd
    have hh:=mem_Ico.mp hd
    apply sum_eq_zero
    intro a _
    rw [ite_eq_right (by omega)]
  rw [hzero,add_zero]
  simp only [and_true]
  congr 1
  unfold extraCross
  apply sum_congr rfl
  intro d hd
  rw [sum_row_split (n-d) (by have h:=mem_Ico.mp hd;omega)]
  simp only [lt_irrefl,ite_false,zero_add]
  apply sum_congr rfl
  intro a ha
  rw [ite_eq_left (by have h:=mem_Ico.mp ha;omega)]

theorem double_gap_lower {n:ℕ}(hn:2≤ n)(c e:ℝ)(hc:0≤ c)(v:PairState n→ℝ):
    (∑d∈Ico 1 n,gapContribution c e 0 v d)+
      (∑d∈Ico 2 n,c*(pairVal v (d-1) 1-pairVal v 0 d)^2)+ extraCross c v≤
      pairEnergy c v-(1-e)*pairNorm v:=by
  have h:=pair_star_lower c hc v
  rw [starCross_decomp hn,adjCross_reduce hn,potential_coords,starSame_coords] at h
  rw [pairNorm_coords]
  have hs:(∑d∈Ico 1 n,gapContribution c e 0 v d)=
      (∑d∈Ico 1 n,∑a∈range (n-d),(1-c)*(d:ℝ)*(pairVal v a d)^2)-
      (1-e)*(∑d∈Ico 1 n,∑a∈range (n-d),(pairVal v a d)^2)+
      (∑d∈Ico 1 n,∑a∈range (n-d),if 0< a then (pairVal v a d-pairVal v 0 d)^2 else 0):=by
    rw [mul_sum,←sum_sub_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro d hd
    rw [gapContribution_eq c e 0 v (mem_Ico.mp hd).2,zero_mul,add_zero]
    congr 1
    rw [mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro a _
    unfold gapT
    ring
  rw [hs]
  linarith

theorem elim_double_leaf (t x a b:ℝ)(ht:0< t+ 3/2):
    t/(t+ 3/2)*a^2+(1/2:ℝ)*t/(t+ 3/2)*b^2+
       ((1/2:ℝ)/(t+ 3/2))*(a-b)^2≤ t*x^2+(x-a)^2+(1/2:ℝ)*(x-b)^2:=by
  have h:0≤((t+ 3/2)*x-a-b/2)^2/(t+ 3/2):=div_nonneg (sq_nonneg _) ht.le
  have he:t*x^2+(x-a)^2+(1/2:ℝ)*(x-b)^2-
      (t/(t+ 3/2)*a^2+(1/2:ℝ)*t/(t+ 3/2)*b^2+((1/2:ℝ)/(t+ 3/2))*(a-b)^2)=
      ((t+ 3/2)*x-a-b/2)^2/(t+ 3/2):=by
    generalize hT : t+(3/2:ℝ)=T at *
    field_simp [ht.ne']
    rw [←hT]
    ring
  linarith

theorem double_sum_swap {n:ℕ}(F:ℕ→ℕ→ℝ):
    ∑d∈Ico 2 n,∑a∈Ico 1 (n-d),F d (a+ d)=∑r∈Ico 3 n,∑d∈Ico 2 r,F d r:=by
  rw [sum_sigma',sum_sigma']
  apply Finset.sum_bij (fun z _=>(⟨z.2+ z.1,z.1⟩:Σ _:ℕ,ℕ))
  · intro z hz
    obtain ⟨hd,ha⟩:=mem_sigma.mp hz
    obtain ⟨hd1,hdn⟩:=mem_Ico.mp hd
    obtain ⟨ha1,han⟩:=mem_Ico.mp ha
    apply mem_sigma.mpr
    change z.2+ z.1∈Ico 3 n ∧ z.1∈Ico 2 (z.2+ z.1)
    exact ⟨mem_Ico.mpr (by constructor<;>omega),mem_Ico.mpr (by constructor<;>omega)⟩
  · intro x hx y hy he
    have h1:=congrArg Sigma.fst he
    have h2:=congrArg (fun z:Σ _:ℕ,ℕ=>z.2) he
    change x.2+ x.1=y.2+ y.1 at h1
    change x.1=y.1 at h2
    have h3:x.2=y.2:=by omega
    rcases x with ⟨x1,x2⟩
    rcases y with ⟨y1,y2⟩
    cases h2;cases h3;rfl
  · intro z hz
    obtain ⟨hr,hd⟩:=mem_sigma.mp hz
    obtain ⟨hr1,hrn⟩:=mem_Ico.mp hr
    obtain ⟨hd1,hdr⟩:=mem_Ico.mp hd
    refine ⟨⟨z.2,z.1-z.2⟩,?_ ,?_⟩
    · apply mem_sigma.mpr
      change z.2∈Ico 2 n ∧ z.1-z.2∈Ico 1 (n-z.2)
      exact ⟨mem_Ico.mpr (by constructor<;>omega),mem_Ico.mpr (by constructor<;>omega)⟩
    · rcases z with ⟨z1,z2⟩
      change (⟨z1-z2+ z2,z2⟩:Σ _:ℕ,ℕ)=⟨z1,z2⟩
      dsimp at hr1 hrn hd1 hdr
      rw [Nat.sub_add_cancel (by omega)]
  · intro z _
    rfl

/-- Retain only the d=2 squared boundary differences. -/
theorem double_leaf_selected {n:ℕ}(e:ℝ)(v:PairState n→ℝ){d a:ℕ}(ht:0≤ gapT (1/2) e d):
    p6 e d*(pairVal v 0 d)^2+(1/2:ℝ)*p6 e d*(pairVal v 0 (a+ d))^2+
      (if d=2 then w6 e*((pairVal v 0 d)^2/2-(pairVal v 0 (a+ d))^2) else 0)≤
      gapT (1/2) e d*(pairVal v a d)^2+(pairVal v a d-pairVal v 0 d)^2+
        (1/2:ℝ)*(pairVal v a d-pairVal v 0 (a+ d))^2:=by
  have hp:0< gapT (1/2) e d+ 3/2:=by linarith
  have hel:=elim_double_leaf (gapT (1/2) e d) (pairVal v a d) (pairVal v 0 d) (pairVal v 0 (a+ d)) hp
  simp only [mul_div_assoc] at hel
  have hnon:0≤(1/2:ℝ)/(gapT (1/2) e d+ 3/2):=by positivity
  by_cases hd:d=2
  · subst d
    rw [ite_eq_left rfl]
    have hsq:(pairVal v 0 2)^2/2-(pairVal v 0 (a+ 2))^2≤
        (pairVal v 0 2-pairVal v 0 (a+ 2))^2:=by nlinarith [sq_nonneg (pairVal v 0 2-2*pairVal v 0 (a+ 2))]
    have hh:=mul_le_mul_of_nonneg_left hsq hnon
    unfold p6 w6
    exact (add_le_add_right hh _).trans hel
  · rw [ite_eq_right hd]
    unfold p6
    simp only [add_zero]
    have hnon2:0≤((1/2:ℝ)/(gapT (1/2) e d+ 3/2))*(pairVal v 0 d-pairVal v 0 (a+ d))^2:=by positivity
    exact (le_add_of_nonneg_right hnon2).trans hel

theorem double_leaf_sum {n:ℕ}(e:ℝ)(v:PairState n→ℝ)(ht:∀d∈Ico 2 n,0≤ gapT (1/2) e d):
    (∑d∈Ico 2 n,∑a∈Ico 1 (n-d),(
      p6 e d*(pairVal v 0 d)^2+(1/2:ℝ)*p6 e d*(pairVal v 0 (a+ d))^2+
      (if d=2 then w6 e*((pairVal v 0 d)^2/2-(pairVal v 0 (a+ d))^2) else 0)))≤
      ∑d∈Ico 2 n,∑a∈Ico 1 (n-d),(
        gapT (1/2) e d*(pairVal v a d)^2+(pairVal v a d-pairVal v 0 d)^2+
          (1/2:ℝ)*(pairVal v a d-pairVal v 0 (a+ d))^2):=by
  apply sum_le_sum
  intro d hd
  apply sum_le_sum
  intro a ha
  exact double_leaf_selected e v (ht d hd)

#print axioms double_gap_lower
#print axioms double_leaf_sum
#print axioms double_sum_swap
end
end Pancake
