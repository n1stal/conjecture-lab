module

public import PositiveEndpoint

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
open scoped BigOperators
open Finset
noncomputable section
set_option maxHeartbeats 2000000

def pairBilin {n:ℕ}(c:ℝ)(u v:PairState n→ℝ):ℝ:=
  ∑p:PairState n,∑k:Fin n,(u p*v p-pairWeight c p k*u p*v (pairFlip p k))

theorem pairBilin_symm {n:ℕ}(c:ℝ)(u v:PairState n→ℝ):
    pairBilin c u v=pairBilin c v u:=by
  unfold pairBilin
  simp_rw [sum_sub_distrib]
  congr 1
  · apply sum_congr rfl
    intro p hp
    apply sum_congr rfl
    intro k hk
    ring
  · rw [sum_comm]
    conv_rhs=>rw [sum_comm]
    apply sum_congr rfl
    intro k hk
    let e : Equiv.Perm (PairState n):=(pairFlip_involutive k).toPerm _
    calc
      _=∑p:PairState n,pairWeight c (e p) k*u (e p)*v (pairFlip (e p) k):=(Equiv.sum_comp e (fun p=>pairWeight c p k*u p*v (pairFlip p k))).symm
      _=_:=by
        apply sum_congr rfl
        intro p hp
        change pairWeight c (pairFlip p k) k*u (pairFlip p k)*v (pairFlip (pairFlip p k) k)=_
        rw [pairWeight_flip,show pairFlip (pairFlip p k) k=p from pairFlip_involutive k p]
        ring

theorem pairBilin_row {n:ℕ}(c:ℝ)(u v:PairState n→ℝ):
    pairBilin c u v=∑p:PairState n,u p*∑k:Fin n,(v p-pairWeight c p k*v (pairFlip p k)):=by
  unfold pairBilin
  apply sum_congr rfl
  intro p hp
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  ring

theorem pairEnergy_add_scaled {n:ℕ}(c t:ℝ)(u v:PairState n→ℝ):
    pairEnergy c (fun p=>u p+t*v p)=pairEnergy c u+2*t*pairBilin c v u+t^2*pairEnergy c v:=by
  have hsym:=pairBilin_symm c u v
  have h:pairEnergy c (fun p=>u p+t*v p)=pairEnergy c u+t*pairBilin c u v+t*pairBilin c v u+t^2*pairEnergy c v:=by
    unfold pairEnergy pairBilin
    simp_rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    apply sum_congr rfl
    intro k hk
    ring
  rw [h,hsym]
  ring

theorem pairNorm_add_scaled {n:ℕ}(t:ℝ)(u v:PairState n→ℝ):
    pairNorm (fun p=>u p+t*v p)=pairNorm u+2*t*(∑p:PairState n,u p*v p)+t^2*pairNorm v:=by
  unfold pairNorm
  rw [mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  ring

def boundaryFlag {n:ℕ}(p:PairState n):ℝ:=if p.a.val=0∧2≤ pairGap p then 1 else 0

theorem boundary_sum {n:ℕ}(F:ℕ→ℕ→ℝ):
    (∑p:PairState n,boundaryFlag p*F p.a.val (pairGap p))=∑d∈Ico 2 n,F 0 d:=by
  unfold boundaryFlag
  rw [sum_pair_coords (fun a d=>(if a=0∧2≤ d then (1:ℝ) else 0)*F a d)]
  have he (d:ℕ)(hd:d∈Ico 1 n):
      (∑a∈range (n-d),(if a=0∧2≤ d then (1:ℝ) else 0)*F a d)=if 2≤ d then F 0 d else 0:=by
    have hdN:=mem_Ico.mp hd
    rw [sum_eq_single 0]
    · by_cases h:2≤ d <;> simp [h]
    · intro a ha hne
      simp [hne]
    · intro h
      exfalso
      exact h (mem_range.mpr (by omega))
  rw [sum_congr rfl he,←sum_filter]
  congr 1
  ext d
  simp [mem_Ico]

theorem boundary_norm {n:ℕ}(_hn:2≤ n):
    pairNorm (boundaryFlag (n:=n))=((n-2:ℕ):ℝ):=by
  have he (p:PairState n):(boundaryFlag p)^2=boundaryFlag p*1:=by unfold boundaryFlag;split_ifs <;> norm_num
  unfold pairNorm
  simp_rw [he]
  rw [boundary_sum (fun _ _=>1)]
  simp [Nat.card_Ico]

theorem distTrial_action {n:ℕ}(p:PairState n)(c:ℝ)(g:ℕ→ℝ):
    (∑k:Fin n,(distTrial g p-pairWeight c p k*distTrial g (pairFlip p k)))=
      (pairGap p:ℝ)*g (pairGap p)-c*(∑j∈range (pairGap p),g (p.a.val+1+j)):=by
  have hf(k:Fin n):distTrial g p-pairWeight c p k*distTrial g (pairFlip p k)=
      if pairCross p k then g (pairGap p)-c*g (pairGap (pairFlip p k)) else 0:=by
    by_cases h:pairCross p k
    · simp [h,distTrial,pairWeight]
    · simp [h,distTrial,pairWeight,distTrial_gap_pres p k h]
  simp_rw [hf]
  rw [←sum_filter]
  change (∑k∈crossIndices p,(g (pairGap p)-c*g (pairGap (pairFlip p k))))=_
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,cross_card,←mul_sum,distTrial_cross_sum]

theorem boundary_bilin {n:ℕ}(c:ℝ)(g:ℕ→ℝ):
    pairBilin c (boundaryFlag (n:=n)) (distTrial g)=
      ∑d∈Ico 2 n,((d:ℝ)*g d-c*∑j∈range d,g (1+j)):=by
  rw [pairBilin_row]
  simp_rw [distTrial_action]
  exact boundary_sum (fun a d=>(d:ℝ)*g d-c*∑j∈range d,g (a+1+j))

theorem boundary_inner {n:ℕ}(g:ℕ→ℝ):
    ∑p:PairState n,distTrial g p*boundaryFlag p=∑d∈Ico 2 n,g d:=by
  simp_rw [mul_comm (distTrial g _),distTrial]
  exact boundary_sum (fun _ d=>g d)

theorem boundary_flip_value {n:ℕ}(p:PairState n)(k:Fin n)
    (hp:p.a.val=0)(hd:2≤ pairGap p):
    boundaryFlag (pairFlip p k)=if k.val=0∨k.val=p.b.val then 1 else 0:=by
  have hbp:2≤ p.b.val:=by unfold pairGap at hd;omega
  by_cases hB:p.b.val≤ k.val
  · obtain ⟨ha,hb⟩:=pairFlip_both p k hB
    unfold boundaryFlag pairGap
    rw [ha,hb,hp]
    by_cases h:k.val=p.b.val
    · simp [h,hbp]
    · have hn:k.val≠0:=by omega
      have hn2:k.val-p.b.val≠0:=by omega
      simp [h,hn,hn2]
  · have hC:pairCross p k:=⟨by omega,lt_of_not_ge hB⟩
    obtain ⟨ha,hb⟩:=pairFlip_cross p k hC
    unfold boundaryFlag pairGap
    rw [ha,hb,hp,Nat.sub_zero]
    by_cases h:k.val=0
    · simp [h,hbp]
    · have hn:k.val≠p.b.val:=by omega
      simp [h,hn]

theorem boundary_row {n:ℕ}(c:ℝ)(p:PairState n)(hp:p.a.val=0)(hd:2≤ pairGap p):
    ∑k:Fin n,(boundaryFlag p-pairWeight c p k*boundaryFlag (pairFlip p k))=(n:ℝ)-1-c:=by
  have hbp:2≤ p.b.val:=by unfold pairGap at hd;omega
  have he:boundaryFlag p=1:=by simp [boundaryFlag,hp,hd]
  have hf(k:Fin n):pairWeight c p k*boundaryFlag (pairFlip p k)=
      (if k.val=0 then c else 0)+(if k.val=p.b.val then 1 else 0):=by
    rw [boundary_flip_value p k hp hd]
    by_cases h:k.val=0
    · have hc:pairCross p k:=by unfold pairCross;omega
      simp [pairWeight,hc,h,show 0≠p.b.val by omega]
    · by_cases hj:k.val=p.b.val
      · have hc:¬pairCross p k:=by unfold pairCross;omega
        simp [pairWeight,hc,hj,show p.b.val≠0 by omega]
      · simp [h,hj]
  simp_rw [he,hf,sum_sub_distrib,sum_add_distrib]
  have h0:∃i:Fin n,i.val=0:=⟨⟨0,by have :=p.b.isLt;omega⟩,rfl⟩
  obtain ⟨i,hi⟩:=h0
  have h1:∀k:Fin n,k.val=0↔k=i:=by intro k;rw [←hi];exact ⟨Fin.ext,congrArg Fin.val⟩
  have h2:∀k:Fin n,k.val=p.b.val↔k=p.b:=by intro k;exact ⟨Fin.ext,congrArg Fin.val⟩
  simp_rw [h1,h2,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin]
  ring

theorem boundary_energy {n:ℕ}(_hn:2≤ n)(c:ℝ):
    pairEnergy c (boundaryFlag (n:=n))=((n-2:ℕ):ℝ)*((n:ℝ)-1-c):=by
  have he:pairEnergy c (boundaryFlag (n:=n))=pairBilin (n:=n) c boundaryFlag boundaryFlag:=by
    unfold pairEnergy pairBilin
    simp [pow_two]
  rw [he]
  rw [pairBilin_row]
  have h(p:PairState n):boundaryFlag p*∑k:Fin n,(boundaryFlag p-pairWeight c p k*boundaryFlag (pairFlip p k))=
    boundaryFlag p*((n:ℝ)-1-c):=by
    by_cases hp:p.a.val=0∧2≤ pairGap p
    · rw [boundary_row c p hp.1 hp.2]
    · simp [boundaryFlag,hp]
  simp_rw [h]
  rw [boundary_sum (fun _ _=>((n:ℝ)-1-c)),sum_const,nsmul_eq_mul,Nat.card_Ico]

#print axioms boundary_energy
end
end Pancake
