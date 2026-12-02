module

public import PositivePairConcavity
public import PositiveNaturalEigen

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
set_option maxHeartbeats 2000000

def distTrial {n:ℕ}(x:ℕ→ℝ)(p:PairState n):ℝ:=x (pairGap p)

theorem distTrial_norm {n:ℕ}(x:ℕ→ℝ):
    pairNorm (distTrial (n:=n) x)=∑d∈Ico 1 n,((n-d:ℕ):ℝ)*(x d)^2:=by
  unfold pairNorm distTrial
  rw [sum_pair_coords (fun _ d=>x d^2)]
  simp [nsmul_eq_mul]

theorem distTrial_cross_sum {n:ℕ}(p:PairState n)(x:ℕ→ℝ):
    ∑k∈crossIndices p,x (pairGap (pairFlip p k))=
      ∑t∈range (pairGap p),x (p.a.val+1+t):=by
  apply sum_bij (fun k _=>p.b.val-k.val-1)
  · intro k hk
    have h:pairCross p k:=(mem_filter.mp hk).2
    apply mem_range.mpr
    unfold pairGap
    exact by obtain ⟨h1,h2⟩:=h;omega
  · intro k hk l hl h
    have hK:pairCross p k:=(mem_filter.mp hk).2
    have hL:pairCross p l:=(mem_filter.mp hl).2
    apply Fin.ext
    obtain ⟨_,_⟩:=hK
    obtain ⟨_,_⟩:=hL
    omega
  · intro t ht
    have h:=mem_range.mp ht
    have hn:=p.b.isLt
    have hp:=pair_lt p
    unfold pairGap at h
    let k:Fin n:=⟨p.b.val-(t+1),by omega⟩
    refine ⟨k,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · unfold pairCross
      dsimp [k]
      omega
    · dsimp [k]
      omega
  · intro k hk
    have h:pairCross p k:=(mem_filter.mp hk).2
    obtain ⟨ha,hb⟩:=pairFlip_cross p k h
    unfold pairGap
    rw [ha,hb]
    congr 1
    obtain ⟨_,_⟩:=h
    omega

theorem distTrial_gap_pres {n:ℕ}(p:PairState n)(k:Fin n)(h:¬pairCross p k):
    pairGap (pairFlip p k)=pairGap p:=by
  by_cases hB:p.b.val≤ k.val
  · obtain ⟨ha,hb⟩:=pairFlip_both p k hB
    unfold pairGap
    rw [ha,hb]
    have hh:=pair_lt p
    omega
  · have hA:k.val< p.a.val:=by unfold pairCross at h;omega
    rw [pairFlip_neither p k hA]

theorem distTrial_row {n:ℕ}(c:ℝ)(x:ℕ→ℝ)(p:PairState n):
    ∑k:Fin n,(distTrial x p^2-pairWeight c p k*distTrial x p*distTrial x (pairFlip p k)) =
      (pairGap p:ℝ)*(x (pairGap p))^2-c*x (pairGap p)*∑t∈range (pairGap p),x (p.a.val+1+t):=by
  have he (k:Fin n):distTrial x p^2-pairWeight c p k*distTrial x p*distTrial x (pairFlip p k)=
      if pairCross p k then (x (pairGap p))^2-c*x (pairGap p)*x (pairGap (pairFlip p k)) else 0:=by
    by_cases h:pairCross p k
    · simp [h,distTrial,pairWeight]
    · simp [h,distTrial,pairWeight,distTrial_gap_pres p k h]
      ring
  simp_rw [he]
  rw [←sum_filter]
  change (∑ k ∈ (crossIndices p), ((x (pairGap p))^2 - c * x (pairGap p) * x (pairGap (pairFlip p k)))) = _
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,cross_card,←mul_sum,distTrial_cross_sum]

theorem distTrial_energy {n:ℕ}(c:ℝ)(x:ℕ→ℝ):
    pairEnergy c (distTrial (n:=n) x)=
    ∑d∈Ico 1 n,x d*(((n-d:ℕ):ℝ)*(d:ℝ)*x d-c*windowNat n d x):=by
  unfold pairEnergy
  simp_rw [distTrial_row]
  rw [sum_pair_coords (fun a d=>(d:ℝ)*x d^2-c*x d*∑t∈range d,x (a+1+t))]
  apply sum_congr rfl
  intro d hd
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,←mul_sum]
  unfold windowNat
  ring

theorem distTrial_strict {n:ℕ}(hn:2≤ n)(x:ℕ→ℝ)(c l:ℝ)
    (hc:0< c)(hc1:c< 1)(hl:0< l)(hl1:l< 1)(hx:∀i,1≤ i→i≤ n→0< x i)
    (hmean:l≤(1-c)*((n:ℝ)+1)/2)
    (he:∀i,1≤ i→i≤ n→((i:ℝ)-l)*x i=c*tailNat n i x):
    0< pairNorm (distTrial (n:=n) x)∧pairEnergy c (distTrial (n:=n) x)< l*pairNorm (distTrial (n:=n) x):=by
  have hF:=deltaF_pos hn x c l hc hc1 hl hl1 hx hmean he
  rw [distTrial_norm,distTrial_energy,mul_sum]
  constructor
  · apply sum_pos'
    · intro d hd
      positivity
    · refine ⟨1,mem_Ico.mpr (by omega),?_⟩
      have h1:0<(x 1)^2:=sq_pos_of_pos (hx 1 (by omega) (by omega))
      have hN:0<((n-1:ℕ):ℝ):=by exact_mod_cast (show 0< n-1 by omega)
      exact mul_pos hN h1
  · apply sum_lt_sum_of_nonempty (s:=Ico 1 n) ⟨1,mem_Ico.mpr (by omega)⟩
    intro d hd
    obtain ⟨h1,h2⟩:=mem_Ico.mp hd
    have hxD:0< x d:=hx d h1 h2.le
    have hC:0< c*x d:=mul_pos hc hxD
    have hdF:=hF d h1 h2
    unfold deltaF at hdF
    have hW:=mul_lt_mul_of_pos_left (show ((n-d:ℕ):ℝ)*tailNat n d x< windowNat n d x by linarith) hC
    have hE:=he d h1 h2.le
    have hEq: x d*(((n-d:ℕ):ℝ)*(d:ℝ)*x d-c*((n-d:ℕ):ℝ)*tailNat n d x)=
        l*(((n-d:ℕ):ℝ)*x d^2):=by linear_combination x d*((n-d:ℕ):ℝ)*hE
    nlinarith only [hW,hEq]

#print axioms distTrial_strict
end
end Pancake
