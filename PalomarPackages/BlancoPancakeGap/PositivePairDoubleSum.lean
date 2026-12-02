module

public import PositivePairDoubleElim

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

theorem sum_two_split {R:Type*}[AddCommMonoid R](n:ℕ)(hn:3≤ n)(f:ℕ→R):
    ∑d∈Ico 2 n,f d=f 2+∑d∈Ico 3 n,f d:=by
  have he:Ico 2 n=insert 2 (Ico 3 n):=by ext d;simp;omega
  rw [he,sum_insert (by simp)]

theorem sum_shift_two {n:ℕ}(hn:3≤ n)(f:ℕ→ℝ):
    ∑a∈Ico 1 (n-2),f (a+ 2)=∑d∈Ico 3 n,f d:=by
  rw [Finset.sum_Ico_eq_sum_range,Finset.sum_Ico_eq_sum_range]
  have he:n-2-1=n-3:=by omega
  rw [he]
  apply sum_congr rfl
  intro i _
  congr 1
  omega

theorem selected_diag_sum {n:ℕ}(hn:3≤ n)(e:ℝ)(v:PairState n→ℝ):
    (∑d∈Ico 2 n,∑a∈Ico 1 (n-d),
      (p6 e d*(pairVal v 0 d)^2+(1/2:ℝ)*p6 e d*(pairVal v 0 (a+ d))^2+
        (if d=2 then w6 e*((pairVal v 0 d)^2/2-(pairVal v 0 (a+ d))^2) else 0)))=
      ∑d∈Ico 2 n,(((n-d-1:ℕ):ℝ)*p6 e d+
        (if d=2 then ((n-3:ℕ):ℝ)*w6 e/2 else (1/2:ℝ)*(∑j∈Ico 2 d,p6 e j)-w6 e))*(pairVal v 0 d)^2:=by
  let B:=fun d:ℕ=>pairVal v 0 d
  have hs:(∑d∈Ico 2 n,∑a∈Ico 1 (n-d),p6 e d*(B d)^2)=
      ∑d∈Ico 2 n,((n-d-1:ℕ):ℝ)*p6 e d*(B d)^2:=by
    apply sum_congr rfl
    intro d _
    rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
    ring
  have hc:(∑d∈Ico 2 n,∑a∈Ico 1 (n-d),(1/2:ℝ)*p6 e d*(B (a+ d))^2)=
      ∑r∈Ico 3 n,((1/2:ℝ)*(∑d∈Ico 2 r,p6 e d))*(B r)^2:=by
    rw [double_sum_swap (fun d r=>(1/2:ℝ)*p6 e d*(B r)^2)]
    apply sum_congr rfl
    intro r _
    rw [mul_sum,sum_mul]
  have hd:(∑d∈Ico 2 n,∑a∈Ico 1 (n-d),if d=2 then w6 e*((B d)^2/2-(B (a+ d))^2) else 0)=
      ((n-3:ℕ):ℝ)*w6 e/2*(B 2)^2 - w6 e*(∑r∈Ico 3 n,(B r)^2):=by
    rw [sum_eq_single 2]
    · simp only [ite_true]
      simp_rw [mul_sub]
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Ico,←mul_sum,sum_shift_two hn (fun r=>B r^2),show n-2-1=n-3 by omega]
      ring
    · intro d _ hd
      simp [hd]
    · intro hh
      exfalso
      exact hh (mem_Ico.mpr (by omega))
  change (∑d∈Ico 2 n,∑a∈Ico 1 (n-d),
    (p6 e d*(B d)^2+(1/2:ℝ)*p6 e d*(B (a+ d))^2+
      (if d=2 then w6 e*((B d)^2/2-(B (a+ d))^2) else 0)))=_
  simp_rw [sum_add_distrib]
  rw [hs,hc,hd]
  have he:(∑d∈Ico 2 n,(((n-d-1:ℕ):ℝ)*p6 e d+
      (if d=2 then ((n-3:ℕ):ℝ)*w6 e/2 else (1/2:ℝ)*(∑j∈Ico 2 d,p6 e j)-w6 e))*(B d)^2)=
      (∑d∈Ico 2 n,((n-d-1:ℕ):ℝ)*p6 e d*(B d)^2)+
      ((n-3:ℕ):ℝ)*w6 e/2*(B 2)^2+
      ∑d∈Ico 3 n,((1/2:ℝ)*(∑j∈Ico 2 d,p6 e j)-w6 e)*(B d)^2:=by
    have hcorr':(∑d∈Ico 2 n,(if d=2 then ((n-3:ℕ):ℝ)*w6 e/2 else
          (1/2:ℝ)*(∑j∈Ico 2 d,p6 e j)-w6 e)*(B d)^2)=
        ((n-3:ℕ):ℝ)*w6 e/2*(B 2)^2+
        ∑d∈Ico 3 n,((1/2:ℝ)*(∑j∈Ico 2 d,p6 e j)-w6 e)*(B d)^2:=by
      rw [sum_two_split n hn]
      simp only [ite_true]
      congr 1
      apply sum_congr rfl
      intro d hd
      rw [ite_eq_right (by have h:=mem_Ico.mp hd;omega)]
    simp_rw [add_mul,sum_add_distrib]
    rw [hcorr']
    ring
  rw [he]
  simp_rw [sub_mul,sum_sub_distrib,←mul_sum]
  ring

theorem D6_diag {n:ℕ}(hn:3≤ n)(e:ℝ)(v:PairState n→ℝ)
    (ht:∀d∈Ico 2 n,0≤ gapT (1/2) e d):
    ∑d∈Ico 2 n,(D6 n e d-1/2)*(pairVal v 0 d)^2≤
      (∑d∈Ico 2 n,gapContribution (1/2) e 0 v d)+ extraCross (1/2) v:=by
  have h:=double_leaf_sum e v ht
  rw [selected_diag_sum hn] at h
  have hright:(∑d∈Ico 2 n,gapContribution (1/2) e 0 v d)+ extraCross (1/2) v=
    (∑d∈Ico 2 n,gapT (1/2) e d*(pairVal v 0 d)^2)+
    ∑d∈Ico 2 n,∑a∈Ico 1 (n-d),
      (gapT (1/2) e d*(pairVal v a d)^2+(pairVal v a d-pairVal v 0 d)^2+
      (1/2:ℝ)*(pairVal v a d-pairVal v 0 (a+ d))^2):=by
    unfold gapContribution extraCross
    simp only [add_zero]
    rw [sum_add_distrib,add_assoc,←sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro d _
    rw [←sum_add_distrib]
  rw [hright]
  have hl:(∑d∈Ico 2 n,(D6 n e d-1/2)*(pairVal v 0 d)^2)=
    (∑d∈Ico 2 n,gapT (1/2) e d*(pairVal v 0 d)^2)+
    ∑d∈Ico 2 n,(((n-d-1:ℕ):ℝ)*p6 e d+
      (if d=2 then ((n-3:ℕ):ℝ)*w6 e/2 else (1/2:ℝ)*(∑j∈Ico 2 d,p6 e j)-w6 e))*(pairVal v 0 d)^2:=by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro d _
    unfold D6
    by_cases hd:d=2
    · subst d
      rw [ite_eq_left rfl,ite_eq_left rfl]
      have he:n-2-1=n-3:=by omega
      rw [he]
      ring
    · rw [ite_eq_right hd,ite_eq_right hd]
      ring
  rw [hl]
  exact add_le_add_right h _

theorem double_final_center {n:ℕ}(hn:2≤ n)(e:ℝ)(v:PairState n→ℝ)
    (hleaf:∀d∈Ico 2 n,0< 1+ e-q6 n e d):
    ((e-1/2)+∑d∈Ico 2 n,(e-q6 n e d)/(1+ e-q6 n e d))*(pairVal v 0 1)^2≤
      gapContribution (1/2) e 0 v 1+
        ∑d∈Ico 2 n,((1/2:ℝ)-q6 n e d)*(pairVal v (d-1) 1)^2:=by
  let B:=pairVal v 0 1
  let A:ℕ→ℝ:=fun a=>pairVal v a 1
  let q:ℕ→ℝ:=q6 n e
  have hqsum:(∑d∈Ico 2 n,((1/2:ℝ)-q d)*A (d-1)^2)=
      ∑a∈Ico 1 (n-1),((1/2:ℝ)-q (a+ 1))*A a^2:=by
    rw [shifted_cross_sum hn (fun d=>((1/2:ℝ)-q d)*A (d-1)^2)]
    simp only [Nat.add_sub_cancel]
  have hRsum:(∑d∈Ico 2 n,(e-q d)/(1+ e-q d))=
      ∑a∈Ico 1 (n-1),(e-q (a+ 1))/(1+ e-q (a+ 1)):=
    shifted_cross_sum hn _
  change ((e-1/2)+∑d∈Ico 2 n,(e-q d)/(1+ e-q d))*B^2 ≤
    gapContribution (1/2) e 0 v 1+∑d∈Ico 2 n,((1/2:ℝ)-q d)*A (d-1)^2
  rw [hqsum,hRsum]
  unfold gapContribution
  have hT:gapT (1/2) e 1=e-1/2:=by unfold gapT;simp;ring
  rw [hT,add_zero,add_mul,sum_mul,add_assoc,←sum_add_distrib]
  change (e-1/2)*B^2+(∑a∈Ico 1 (n-1),((e-q (a+ 1))/(1+ e-q (a+ 1)))*B^2) ≤
    (e-1/2)*B^2+(∑a∈Ico 1 (n-1),(((e-1/2)*A a^2+(A a-B)^2)+(((1/2:ℝ)-q (a+ 1))*A a^2)))
  apply add_le_add_right
  apply sum_le_sum
  intro a ha
  have ha':a+ 1∈Ico 2 n:=by have h:=mem_Ico.mp ha;exact mem_Ico.mpr (by constructor<;>omega)
  have hpos:0< 1+(e-q (a+ 1)):=by linarith [hleaf _ ha']
  have hel:=elim_leaf (e-q (a+ 1)) (A a) B hpos
  convert hel using 1 <;> ring

theorem pair_double_schur {n:ℕ}(hn:3≤ n)(e:ℝ)(v:PairState n→ℝ)
    (ht:∀d∈Ico 2 n,0≤ gapT (1/2) e d)
    (hD:∀d∈Ico 2 n,0< D6 n e d)
    (hleaf:∀d∈Ico 2 n,0< 1+ e-q6 n e d)
    (hcenter:0≤ e-1/2+∑d∈Ico 2 n,(e-q6 n e d)/(1+ e-q6 n e d)):
    (1-e)*pairNorm v≤ pairEnergy (1/2) v:=by
  have h:=double_gap_lower (by omega : 2≤ n) (1/2) e (by norm_num) v
  rw [sum_gap_split n (by omega)] at h
  have hd:=D6_diag hn e v ht
  have hb:∑d∈Ico 2 n,((1/2:ℝ)-q6 n e d)*(pairVal v (d-1) 1)^2 ≤
    ∑d∈Ico 2 n,((D6 n e d-1/2)*(pairVal v 0 d)^2+
      (1/2:ℝ)*(pairVal v (d-1) 1-pairVal v 0 d)^2):=by
    apply sum_le_sum
    intro d hd'
    unfold q6
    have he:=elim_boundary (D6 n e d) (1/2) (pairVal v (d-1) 1) (pairVal v 0 d) (hD d hd')
    norm_num at he
    exact he
  rw [sum_add_distrib] at hb
  have hc:=double_final_center (by omega : 2≤ n) e v hleaf
  have hnon:0≤((e-1/2)+∑d∈Ico 2 n,(e-q6 n e d)/(1+ e-q6 n e d))*(pairVal v 0 1)^2:=
    mul_nonneg hcenter (sq_nonneg _)
  linarith

#print axioms pair_double_schur
end
end Pancake
