module

public import NegativePairAlgebra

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

theorem window_one {n:ℕ}(g:ℕ→ℝ):windowNat n 1 g=∑j∈Ico 1 n,g j:=by
  unfold windowNat
  simp only [sum_range_one,Nat.add_zero]
  rw [sum_Ico_eq_sum_range]
  apply sum_congr rfl
  intro j hj
  rw [Nat.add_comm]

theorem window_ge_first {n d:ℕ}(hd:1≤ d)(hdn:d< n)(g:ℕ→ℝ)(hg:∀j,0≤ g j):
    g 1≤ windowNat n d g:=by
  unfold windowNat
  have h1:g 1≤∑t∈range d,g (0+1+t):=by
    have h:=single_le_sum (f:=fun t:ℕ=>g (0+1+t)) (fun i _=>hg _) (mem_range.mpr (show 0< d by omega))
    simpa using h
  apply le_trans h1
  exact single_le_sum (f:=fun a:ℕ=>∑t∈range d,g (a+1+t))
    (fun a _=>sum_nonneg (fun j _=>hg (a+1+j))) (mem_range.mpr (show 0< n-d by omega))

theorem dist_trial_upper {n:ℕ}(hn:2≤ n)(c l:ℝ)(hc:0≤ c)(g:ℕ→ℝ)(hg:∀j,0≤ g j)(h1:g 1=1):
    pairEnergy c (distTrial (n:=n) g)-l*pairNorm (distTrial (n:=n) g)≤
    ((n:ℝ)-1)*(1-l)-c + ∑d∈Ico 2 n,(((n-d:ℕ):ℝ)*((d:ℝ)-l)*(g d)^2-2*c*g d):=by
  rw [distTrial_energy,distTrial_norm,mul_sum,←sum_sub_distrib]
  have hE:(∑d∈Ico 1 n,(g d*(((n-d:ℕ):ℝ)*(d:ℝ)*g d-c*windowNat n d g)-l*(((n-d:ℕ):ℝ)*g d^2)))=
      ∑d∈Ico 1 n,(((n-d:ℕ):ℝ)*((d:ℝ)-l)*g d^2-c*g d*windowNat n d g):=by
    apply sum_congr rfl
    intro d hd
    ring
  rw [hE,sum_eq_sum_Ico_succ_bot (by omega :1< n),h1,window_one g]
  have hsum:(∑j∈Ico 1 n,g j)=1+∑j∈Ico 2 n,g j:=by
    rw [sum_eq_sum_Ico_succ_bot (by omega :1< n),h1]
  rw [hsum,show ((n-1:ℕ):ℝ)=(n:ℝ)-1 by rw [Nat.cast_sub (by omega :1≤ n),Nat.cast_one]]
  have hL:(∑d∈Ico 2 n,(((n-d:ℕ):ℝ)*((d:ℝ)-l)*g d^2-c*g d*windowNat n d g))≤
      ∑d∈Ico 2 n,(((n-d:ℕ):ℝ)*((d:ℝ)-l)*g d^2-c*g d):=by
    apply sum_le_sum
    intro d hd
    have hh:=window_ge_first (by have :=(mem_Ico.mp hd).1;omega) (mem_Ico.mp hd).2 g hg
    rw [h1] at hh
    have hmul:=mul_le_mul_of_nonneg_left hh (mul_nonneg hc (hg d))
    nlinarith
  have hEq:(∑d∈Ico 2 n,(((n-d:ℕ):ℝ)*((d:ℝ)-l)*g d^2-c*g d))-c*∑d∈Ico 2 n,g d =
      ∑d∈Ico 2 n,(((n-d:ℕ):ℝ)*((d:ℝ)-l)*g d^2-2*c*g d):=by
    rw [mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro d hd
    ring
  norm_num only [Nat.cast_one,one_pow,one_mul,show 1+1=2 by decide]
  nlinarith only [hEq,hL]

theorem window_triangle_sum {n:ℕ}(hn:2≤ n)(g:ℕ→ℝ):
    (∑d∈Ico 2 n,∑j∈range d,g (1+j))=
      ((n-2:ℕ):ℝ)*g 1+∑j∈Ico 2 n,((n-j:ℕ):ℝ)*g j:=by
  have hR(d:ℕ)(hd:d∈Ico 2 n):
      (∑j∈range d,g (1+j))=∑j∈Ico 1 n,if j≤ d then g j else 0:=by
    rw [←sum_filter]
    have he:(Ico 1 n).filter (fun j=>j≤ d)=Ico 1 (d+1):=by
      ext j
      simp [mem_Ico]
      have hh:=mem_Ico.mp hd
      omega
    rw [he,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  rw [sum_congr rfl hR,sum_comm]
  have hC(j:ℕ)(_hj:j∈Ico 1 n):
    (∑d∈Ico 2 n,if j≤ d then g j else 0)=((n-max 2 j:ℕ):ℝ)*g j:=by
    rw [←sum_filter]
    have he:(Ico 2 n).filter (fun d=>j≤ d)=Ico (max 2 j) n:=by
      ext d
      simp [mem_Ico]
    rw [he,sum_const,nsmul_eq_mul,Nat.card_Ico]
  rw [sum_congr rfl hC,sum_eq_sum_Ico_succ_bot (by omega :1< n)]
  norm_num
  apply sum_congr rfl
  intro j hj
  rw [max_eq_right (mem_Ico.mp hj).1]

theorem boundary_shift_cross {n:ℕ}(hn:2≤ n)(c l:ℝ)(g:ℕ→ℝ)(h1:g 1=1):
    pairBilin c (boundaryFlag (n:=n)) (distTrial g)-l*∑p:PairState n,distTrial g p*boundaryFlag p=
      -c*((n-2:ℕ):ℝ)+∑d∈Ico 2 n,((d:ℝ)-l-c*((n-d:ℕ):ℝ))*g d:=by
  rw [boundary_bilin,boundary_inner,sum_sub_distrib,←mul_sum,window_triangle_sum hn,h1,mul_one]
  rw [mul_add,mul_sum,mul_sum]
  have hE:(∑d∈Ico 2 n,((d:ℝ)*g d))-∑d∈Ico 2 n,(c*(((n-d:ℕ):ℝ)*g d))-
      ∑d∈Ico 2 n,(l*g d)=∑d∈Ico 2 n,((d:ℝ)-l-c*((n-d:ℕ):ℝ))*g d:=by
    rw [←sum_sub_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro d hd
    ring
  linarith only [hE]

theorem augmented_trial_upper {n:ℕ}(hn:3≤ n)(c l t:ℝ)(hc:0≤ c)(_ht:0≤ t)
    (g:ℕ→ℝ)(hg:∀j,0≤ g j)(h1:g 1=1):
    pairEnergy c (fun p:PairState n=>distTrial g p+t*boundaryFlag p)-
      l*pairNorm (fun p:PairState n=>distTrial g p+t*boundaryFlag p)≤
      ((n:ℝ)-1)*(1-l)-c+((n:ℝ)-2)*t^2*((n:ℝ)-1-c-l)-2*t*c*((n:ℝ)-2)+
      ∑d∈Ico 2 n,(((n-d:ℕ):ℝ)*((d:ℝ)-l)*(g d)^2+
        2*(-c+t*((d:ℝ)-l-c*((n-d:ℕ):ℝ)))*g d):=by
  have hD:=dist_trial_upper (by omega :2≤ n) c l hc g hg h1
  have hC:=boundary_shift_cross (by omega :2≤ n) c l g h1
  have hB:=boundary_energy (by omega :2≤ n) c
  have hN:=boundary_norm (by omega :2≤ n)
  have hcast:((n-2:ℕ):ℝ)=(n:ℝ)-2:=by rw [Nat.cast_sub (by omega :2≤ n),Nat.cast_ofNat]
  rw [hcast] at hC hB hN
  rw [pairEnergy_add_scaled,pairNorm_add_scaled,hB,hN]
  have hE:(∑d∈Ico 2 n,(((n-d:ℕ):ℝ)*((d:ℝ)-l)*g d^2-2*c*g d))+
      2*t*(∑d∈Ico 2 n,((d:ℝ)-l-c*((n-d:ℕ):ℝ))*g d)=
      ∑d∈Ico 2 n,(((n-d:ℕ):ℝ)*((d:ℝ)-l)*(g d)^2+2*(-c+t*((d:ℝ)-l-c*((n-d:ℕ):ℝ)))*g d):=by
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro d hd
    ring
  have hCc:=congrArg (fun z:ℝ=>2*t*z) hC
  nlinarith only [hD,hE,hCc]
end
end Pancake
