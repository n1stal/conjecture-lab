module

public import PositivePairCoords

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

def gapT (c e:ℝ)(d:ℕ):ℝ:=(1-c)*(d:ℝ)-1+ e
def gapD (n:ℕ)(c e bonus:ℝ)(d:ℕ):ℝ:=
  gapT c e d+ bonus+ c+((n-d-1:ℕ):ℝ)*gapT c e d/(1+ gapT c e d)
def gapQ (n:ℕ)(c e bonus:ℝ)(d:ℕ):ℝ:=c^2/gapD n c e bonus d

def gapContribution {n:ℕ}(c e bonus:ℝ)(v:PairState n→ℝ)(d:ℕ):ℝ:=
  (gapT c e d+ bonus)*(pairVal v 0 d)^2+
    ∑a∈Ico 1 (n-d),(gapT c e d*(pairVal v a d)^2+(pairVal v a d-pairVal v 0 d)^2)

theorem gapContribution_eq {n:ℕ}(c e bonus:ℝ)(v:PairState n→ℝ){d:ℕ}(hd:d< n):
    gapContribution c e bonus v d=
      (∑a∈range (n-d),gapT c e d*(pairVal v a d)^2)+
      (∑a∈range (n-d),if 0< a then (pairVal v a d-pairVal v 0 d)^2 else 0)+
      bonus*(pairVal v 0 d)^2:=by
  unfold gapContribution
  rw [sum_row_split (n-d) (by omega) (fun a=>gapT c e d*(pairVal v a d)^2),
    sum_row_split (n-d) (by omega) (fun a=>if 0< a then (pairVal v a d-pairVal v 0 d)^2 else 0)]
  simp only [lt_irrefl,ite_false,zero_add]
  have hs:(∑a∈Ico 1 (n-d),if 0< a then (pairVal v a d-pairVal v 0 d)^2 else 0)=
      ∑a∈Ico 1 (n-d),(pairVal v a d-pairVal v 0 d)^2:=by
    apply sum_congr rfl
    intro a ha
    rw [ite_eq_left (by have h:=mem_Ico.mp ha;omega)]
  rw [hs,sum_add_distrib]
  ring

theorem gap_sum_lower {n:ℕ}(hn:2≤ n)(c e bonus:ℝ)(hc:0≤ c)(v:PairState n→ℝ):
    (∑d∈Ico 1 n,gapContribution c e bonus v d)+
      (∑d∈Ico 2 n,c*(pairVal v (d-1) 1-pairVal v 0 d)^2)≤
      pairEnergy c v+ bonus*boundaryBonus v-(1-e)*pairNorm v:=by
  have h:=pair_adjstar_lower c hc v
  rw [potential_coords,starSame_coords,adjCross_reduce hn] at h
  rw [bonus_coords,pairNorm_coords]
  have hs:(∑d∈Ico 1 n,gapContribution c e bonus v d)=
      (∑d∈Ico 1 n,∑a∈range (n-d),(1-c)*(d:ℝ)*(pairVal v a d)^2)-
      (1-e)*(∑d∈Ico 1 n,∑a∈range (n-d),(pairVal v a d)^2)+
      (∑d∈Ico 1 n,∑a∈range (n-d),if 0< a then (pairVal v a d-pairVal v 0 d)^2 else 0)+
      bonus*(∑d∈Ico 1 n,(pairVal v 0 d)^2):=by
    rw [mul_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro d hd
    rw [gapContribution_eq c e bonus v (mem_Ico.mp hd).2]
    congr 2
    rw [mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro a _
    unfold gapT
    ring
  rw [hs]
  linarith

theorem elim_leaf (t x b:ℝ)(ht:0< 1+ t):
    t/(1+ t)*b^2≤ t*x^2+(x-b)^2:=by
  have h:0≤((1+ t)*x-b)^2/(1+ t):=div_nonneg (sq_nonneg _) ht.le
  have he:t*x^2+(x-b)^2-t/(1+ t)*b^2=((1+ t)*x-b)^2/(1+ t):=by
    field_simp
    ring
  linarith

theorem elim_boundary (D c a b:ℝ)(hD:0< D):
    (c-c^2/D)*a^2≤(D-c)*b^2+ c*(a-b)^2:=by
  have h:0≤(D*b-c*a)^2/D:=div_nonneg (sq_nonneg _) hD.le
  have he:(D-c)*b^2+ c*(a-b)^2-(c-c^2/D)*a^2=(D*b-c*a)^2/D:=by
    field_simp
    ring
  linarith

theorem eliminate_gap {n:ℕ}(c e bonus:ℝ)(v:PairState n→ℝ){d:ℕ}(_hd:d< n)
    (ht:0≤ gapT c e d)(hD:0< gapD n c e bonus d):
    (c-gapQ n c e bonus d)*(pairVal v (d-1) 1)^2≤
      gapContribution c e bonus v d+ c*(pairVal v (d-1) 1-pairVal v 0 d)^2:=by
  let t:=gapT c e d
  let B:=pairVal v 0 d
  let A:=pairVal v (d-1) 1
  have hsum:(∑a∈Ico 1 (n-d),t/(1+ t)*B^2)≤
      ∑a∈Ico 1 (n-d),(t*(pairVal v a d)^2+(pairVal v a d-B)^2):=by
    apply sum_le_sum
    intro a _
    exact elim_leaf t _ B (by linarith)
  have hc:(∑a∈Ico 1 (n-d),t/(1+ t)*B^2)=((n-d-1:ℕ):ℝ)*t/(1+ t)*B^2:=by
    rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
    ring
  rw [hc] at hsum
  have hel:=elim_boundary (gapD n c e bonus d) c A B hD
  unfold gapD gapQ gapContribution at *
  change (c-c^2/(t+ bonus+ c+((n-d-1:ℕ):ℝ)*t/(1+ t)))*A^2≤
    (t+ bonus)*B^2+(∑a∈Ico 1 (n-d),(t*(pairVal v a d)^2+(pairVal v a d-B)^2))+ c*(A-B)^2
  nlinarith only [hsum,hel]

theorem shifted_cross_sum {n:ℕ}(hn:2≤ n)(f:ℕ→ℝ):
    ∑d∈Ico 2 n,f d=∑a∈Ico 1 (n-1),f (a+ 1):=by
  apply Finset.sum_bij (fun d _=>d-1)
  · intro d hd
    have h:=mem_Ico.mp hd
    exact mem_Ico.mpr (by constructor<;>omega)
  · intro d hd j hj he
    have h:=mem_Ico.mp hd
    have h':=mem_Ico.mp hj
    omega
  · intro a ha
    have h:=mem_Ico.mp ha
    exact ⟨a+ 1,mem_Ico.mpr (by constructor<;>omega),by omega⟩
  · intro d hd
    have h:=mem_Ico.mp hd
    congr 1
    omega

theorem final_center_lower {n:ℕ}(hn:2≤ n)(c e bonus:ℝ)(v:PairState n→ℝ)
    (hleaf:∀d∈Ico 2 n,0< 1+ e-gapQ n c e bonus d):
    ((e-c+ bonus)+∑d∈Ico 2 n,(e-gapQ n c e bonus d)/(1+ e-gapQ n c e bonus d))*(pairVal v 0 1)^2≤
      gapContribution c e bonus v 1+
        ∑d∈Ico 2 n,(c-gapQ n c e bonus d)*(pairVal v (d-1) 1)^2
      :=by
  let B:=pairVal v 0 1
  let A:ℕ→ℝ:=fun a=>pairVal v a 1
  let q:ℕ→ℝ:=gapQ n c e bonus
  have hqsum:(∑d∈Ico 2 n,(c-q d)*A (d-1)^2)=
      ∑a∈Ico 1 (n-1),(c-q (a+ 1))*A a^2:=by
    rw [shifted_cross_sum hn (fun d=>(c-q d)*A (d-1)^2)]
    simp only [Nat.add_sub_cancel]
  have hRsum:(∑d∈Ico 2 n,(e-q d)/(1+ e-q d))=
      ∑a∈Ico 1 (n-1),(e-q (a+ 1))/(1+ e-q (a+ 1)):=
    shifted_cross_sum hn _
  change ((e-c+ bonus)+∑d∈Ico 2 n,(e-q d)/(1+ e-q d))*B^2 ≤
    gapContribution c e bonus v 1+∑d∈Ico 2 n,(c-q d)*A (d-1)^2
  rw [hqsum,hRsum]
  unfold gapContribution
  have hT:gapT c e 1=e-c:=by unfold gapT;simp;ring
  rw [hT,add_mul,sum_mul,add_assoc,←sum_add_distrib]
  change (e-c+ bonus)*B^2+(∑a∈Ico 1 (n-1),((e-q (a+ 1))/(1+ e-q (a+ 1)))*B^2) ≤
    (e-c+ bonus)*B^2+(∑a∈Ico 1 (n-1),(((e-c)*A a^2+(A a-B)^2)+((c-q (a+ 1))*A a^2)))
  apply add_le_add_right
  apply sum_le_sum
  intro a ha
  have ha':a+ 1∈Ico 2 n:=by have h:=mem_Ico.mp ha;exact mem_Ico.mpr (by constructor<;>omega)
  have hpos:0< 1+(e-q (a+ 1)):=by linarith [hleaf _ ha']
  have hel:=elim_leaf (e-q (a+ 1)) (A a) B hpos
  convert hel using 1 <;> ring

/-- Exact all-dimensional star Schur comparison; all remaining hypotheses are
scalar rational inequalities in n, c, epsilon and the boundary bonus. -/
theorem pair_adjstar_schur {n:ℕ}(hn:2≤ n)(c e bonus:ℝ)(hc:0≤ c)(v:PairState n→ℝ)
    (ht:∀d∈Ico 2 n,0≤ gapT c e d)
    (hD:∀d∈Ico 2 n,0< gapD n c e bonus d)
    (hleaf:∀d∈Ico 2 n,0< 1+ e-gapQ n c e bonus d)
    (hcenter:0≤ e-c+ bonus+∑d∈Ico 2 n,(e-gapQ n c e bonus d)/(1+ e-gapQ n c e bonus d)):
    (1-e)*pairNorm v≤ pairEnergy c v+ bonus*boundaryBonus v :=by
  have h:=gap_sum_lower hn c e bonus hc v
  rw [sum_gap_split n hn,add_assoc,←sum_add_distrib] at h
  have hg:∑d∈Ico 2 n,(c-gapQ n c e bonus d)*(pairVal v (d-1) 1)^2 ≤
      ∑d∈Ico 2 n,(gapContribution c e bonus v d+ c*(pairVal v (d-1) 1-pairVal v 0 d)^2):=by
    apply sum_le_sum
    intro d hd
    exact eliminate_gap c e bonus v (mem_Ico.mp hd).2 (ht d hd) (hD d hd)
  have hf:=final_center_lower hn c e bonus v hleaf
  have hr:0≤((e-c+ bonus)+∑d∈Ico 2 n,(e-gapQ n c e bonus d)/(1+ e-gapQ n c e bonus d))*(pairVal v 0 1)^2:=
    mul_nonneg hcenter (sq_nonneg _)
  linarith

#print axioms pair_adjstar_schur
end
end Pancake
