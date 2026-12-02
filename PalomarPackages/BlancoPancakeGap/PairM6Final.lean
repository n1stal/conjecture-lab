module

public import PairM6Scalar96
public import PairM6Rounding
public import PairM6Chunk0
public import PairM6Chunk1
public import PairM6Chunk2
public import PairM6Chunk3
public import PairM6Chunk4
public import PairM6Chunk5
public import NaturalRatio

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

theorem cast_p6Rat (e:ℚ)(d:ℕ):(p6Rat e d:ℝ)=p6 (e:ℝ) d:=by
  unfold p6Rat p6
  push_cast
  rw [cast_gapTRat]
  norm_num

theorem cast_w6Rat (e:ℚ):(w6Rat e:ℝ)=w6 (e:ℝ):=by
  unfold w6Rat w6
  push_cast
  rw [cast_gapTRat]
  norm_num

theorem cast_D6Rat (n:ℕ)(e:ℚ)(d:ℕ):(D6Rat n e d:ℝ)=D6 n (e:ℝ) d:=by
  unfold D6Rat D6
  split_ifs <;> push_cast <;> simp_rw [cast_gapTRat,cast_p6Rat,cast_w6Rat] <;> norm_num

theorem cast_q6Rat (n:ℕ)(e:ℚ)(d:ℕ):(q6Rat n e d:ℝ)=q6 n (e:ℝ) d:=by
  unfold q6Rat q6
  push_cast
  rw [cast_D6Rat]

theorem cast_center6Rat (n:ℕ):
    (center6Rat n:ℝ)=(e6Rat n:ℝ)-1/2+
      ∑d∈Ico 2 n,((e6Rat n:ℝ)-q6 n (e6Rat n:ℝ) d)/(1+(e6Rat n:ℝ)-q6 n (e6Rat n:ℝ) d):=by
  unfold center6Rat
  push_cast
  simp_rw [cast_q6Rat]

theorem finite6_scalar (i:Fin 96)(hn:7≤ i.val):
    (∀d∈Ico 2 i.val,0≤ gapTRat (1/2) (e6Rat i.val) d ∧ 0< D6Rat i.val (e6Rat i.val) d ∧ 0< 1+e6Rat i.val-q6Rat i.val (e6Rat i.val) d) ∧ 0≤ center6Rat i.val:=by
  apply check6_to_scalar _ hn
  let j:Fin 16:=⟨i.val%16,by omega⟩
  have h0:i.val=16*(i.val/16)+j.val:=by dsimp[j];omega
  have he:i.val/16< 6:=by have hi:=i.isLt;omega
  have hk:i.val/16=0∨i.val/16=1∨i.val/16=2∨i.val/16=3∨i.val/16=4∨i.val/16=5:=by omega
  rcases hk with h|h|h|h|h|h
  · have hv:i.val=0+j.val:=by omega
    rw [hv]
    exact finite6_chunk0 j
  · have hv:i.val=16+j.val:=by omega
    rw [hv]
    exact finite6_chunk1 j
  · have hv:i.val=32+j.val:=by omega
    rw [hv]
    exact finite6_chunk2 j
  · have hv:i.val=48+j.val:=by omega
    rw [hv]
    exact finite6_chunk3 j
  · have hv:i.val=64+j.val:=by omega
    rw [hv]
    exact finite6_chunk4 j
  · have hv:i.val=80+j.val:=by omega
    rw [hv]
    exact finite6_chunk5 j

theorem finite6_bound {n:ℕ}(hn:7≤ n)(hN:n< 96)(v:PairState n→ℝ):
    (1-(e6Rat n:ℝ))*pairNorm v≤ pairEnergy (1/2) v:=by
  let i:Fin 96:=⟨n,hN⟩
  obtain ⟨hD,hC⟩:=finite6_scalar i hn
  change (∀d∈Ico 2 n,_) at hD
  change 0≤ center6Rat n at hC
  have hCR:0≤(center6Rat n:ℝ):=by exact_mod_cast hC
  rw [cast_center6Rat] at hCR
  apply pair_double_schur (by omega)
  · intro d hd
    have hh:0≤(gapTRat (1/2) (e6Rat n) d:ℝ):=by exact_mod_cast (hD d hd).1
    rw [cast_gapTRat] at hh
    norm_num at hh
    exact hh
  · intro d hd
    have hh:0<(D6Rat n (e6Rat n) d:ℝ):=by exact_mod_cast (hD d hd).2.1
    rwa [cast_D6Rat] at hh
  · intro d hd
    have hh:0<((1+e6Rat n-q6Rat n (e6Rat n) d:ℚ):ℝ):=by exact_mod_cast (hD d hd).2.2
    push_cast at hh
    rwa [cast_q6Rat] at hh
  · exact hCR

theorem large6_bound {n:ℕ}(hn:96≤ n)(v:PairState n→ℝ):
    (1-eps6 n)*pairNorm v≤ pairEnergy (1/2) v:=by
  apply pair_double_schur (by omega)
  · intro d hd
    exact t6_nonneg (by omega) (mem_Ico.mp hd).1
  · intro d hd
    exact (q6_large_bounds96 hn (mem_Ico.mp hd).1 (mem_Ico.mp hd).2).1
  · intro d hd
    have h: q6n n d≤ 1/40:=(q6_large_bounds96 hn (mem_Ico.mp hd).1 (mem_Ico.mp hd).2).2.2
    change q6 n (eps6 n) d≤ 1/40 at h
    linarith [eps6_pos (show 0< n by omega)]
  · exact center6_large96 hn

theorem witnessLambda_large {n:ℕ}(hn:22≤ n):witnessLambda n=1-1/(n:ℚ):=by
  unfold witnessLambda
  split <;> first | omega | rfl

theorem beta2_witness {n:ℕ}(hn:7≤ n)(hN:n< 22):beta2 n<(witnessLambda n:ℝ):=by
  let i:Fin 22:=⟨n,hN⟩
  obtain ⟨hNorm,hE⟩:=finite6_rayleigh i hn
  change 0< witnessNorm n at hNorm
  change witnessEnergy n< witnessLambda n*witnessNorm n at hE
  have hNR:0<(witnessNorm n:ℝ):=by exact_mod_cast hNorm
  have hER:(witnessEnergy n:ℝ)<(witnessLambda n:ℝ)*(witnessNorm n:ℝ):=by exact_mod_cast hE
  let x:Fin n→ℝ:=fun i=>(witnessVal n i:ℝ)
  have hnorm:(witnessNorm n:ℝ)=realNorm x:=by
    unfold witnessNorm realNorm x
    push_cast
    rfl
  have henergy:(witnessEnergy n:ℝ)=realEnergy x:=by
    unfold witnessEnergy realEnergy thresholdSum x
    push_cast
    apply sum_congr rfl
    intro i hi
    congr 2
    apply sum_congr rfl
    intro j hj
    split_ifs <;> simp
  rw [hnorm] at hNR hER
  rw [henergy] at hER
  have h:=beta2_lower (fun i=>(x i:ℂ))
  rw [naturalNorm_real,energy_real] at h
  by_contra hh
  have hm:=mul_le_mul_of_nonneg_right (le_of_not_gt hh) hNR.le
  linarith

theorem pair6_lower_beta {n:ℕ}(hn:7≤ n)(v:PairState n→ℝ):
    beta2 n*pairNorm v≤ pairEnergy (1/2) v:=by
  have hp:0≤ pairNorm v:=by unfold pairNorm;positivity
  by_cases hL:96≤ n
  · exact (mul_le_mul_of_nonneg_right (beta2_lt_one_sub_inv (by omega)).le hp).trans (large6_bound hL v)
  · apply le_trans _ (finite6_bound hn (by omega) v)
    apply mul_le_mul_of_nonneg_right _ hp
    have he:1-(e6Rat n:ℝ)=(witnessLambda n:ℝ):=by unfold e6Rat;push_cast;ring
    rw [he]
    by_cases hN:22≤ n
    · rw [witnessLambda_large hN]
      push_cast
      exact (beta2_lt_one_sub_inv (by omega)).le
    · exact (beta2_witness hn (by omega)).le

#print axioms pair6_lower_beta
end
end Pancake
