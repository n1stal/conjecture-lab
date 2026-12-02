module

public import NegativeScalar
public import NegativePairBound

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

def negT (n:ℕ)(c:ℝ):ℝ:=c/negDen n c
def negG (n:ℕ)(c:ℝ)(d:ℕ):ℝ:=
  if d=1 then 1 else if 2≤ d∧d< n then
    c*(1+c)*((n-d-1:ℕ):ℝ)/(negDen n c*((d:ℝ)-negLambda n)*((n-d:ℕ):ℝ))
  else 0
def negTrial (n:ℕ)(c:ℝ)(p:PairState n):ℝ:=distTrial (negG n c) p+negT n c*boundaryFlag p

theorem negG_one (n:ℕ)(c:ℝ):negG n c 1=1:=by simp [negG]
theorem negG_other {n d:ℕ}(hd:2≤ d)(hdn:d< n)(c:ℝ):
    negG n c d=c*(1+c)*((n-d-1:ℕ):ℝ)/(negDen n c*((d:ℝ)-negLambda n)*((n-d:ℕ):ℝ)):=by
  simp [negG,show d≠1 by omega,hd,hdn]

theorem negG_nonneg {n:ℕ}(hn:3≤ n)(c:ℝ)(hc:0≤ c)(hc1:c< 1)(d:ℕ):0≤ negG n c d:=by
  by_cases h:d=1
  · subst d;simp [negG_one]
  · by_cases hd:2≤ d∧d< n
    · rw [negG_other hd.1 hd.2]
      have hN:=neg_N_pos hn c hc1
      have hE:=neg_eps_pos (by omega :2≤ n)
      have hdR:(2:ℝ)≤ d:=by exact_mod_cast hd.1
      have hD:0<(d:ℝ)-negLambda n:=by unfold negLambda;linarith
      positivity
    · simp [negG,h,hd]

theorem negTrial_nonneg {n:ℕ}(hn:3≤ n)(c:ℝ)(hc:0≤ c)(hc1:c< 1)(p:PairState n):
    0≤ negTrial n c p:=by
  unfold negTrial distTrial negT
  have h:=neg_N_pos hn c hc1
  have hG:=negG_nonneg hn c hc hc1 (pairGap p)
  have hB:0≤ boundaryFlag p:=by unfold boundaryFlag;split_ifs <;> positivity
  positivity

theorem negTrial_norm_pos {n:ℕ}(hn:3≤ n)(c:ℝ):
    0< pairNorm (negTrial n c):=by
  let p:=mkPair n 0 1 (by omega) (by omega)
  have hA:p.a.val=0:=rfl
  have hG:pairGap p=1:=rfl
  have hB:boundaryFlag p=0:=by simp [boundaryFlag,hA,hG]
  have hP:negTrial n c p=1:=by simp [negTrial,distTrial,hG,hB,negG_one]
  unfold pairNorm
  apply sum_pos' (fun _ _=>sq_nonneg _)
  exact ⟨p,mem_univ _,by rw [hP];norm_num⟩

theorem neg_trial_coeff {n d:ℕ}(hn:3≤ n)(_hd:2≤ d)(hdn:d< n)(c:ℝ)(hc1:c< 1):
    -c+negT n c*((d:ℝ)-negLambda n-c*((n-d:ℕ):ℝ))=
      -c*(1+c)*((n-d-1:ℕ):ℝ)/negDen n c:=by
  have hN:=neg_N_pos hn c hc1
  have hcast:((n-d:ℕ):ℝ)=(n:ℝ)-(d:ℝ):=by rw [Nat.cast_sub hdn.le]
  have hcast2:((n-d-1:ℕ):ℝ)=(n:ℝ)-(d:ℝ)-1:=by rw [Nat.cast_sub (by omega :1≤ n-d),hcast,Nat.cast_one]
  rw [hcast,hcast2]
  unfold negT
  field_simp
  unfold negDen negLambda
  ring

theorem neg_trial_term {n d:ℕ}(hn:3≤ n)(hd:2≤ d)(hdn:d< n)(c:ℝ)(hc1:c< 1):
    ((n-d:ℕ):ℝ)*((d:ℝ)-negLambda n)*(negG n c d)^2+
        2*(-c+negT n c*((d:ℝ)-negLambda n-c*((n-d:ℕ):ℝ)))*negG n c d =
      -(c*(1+c)/negDen n c)^2*negTerm n d:=by
  rw [neg_trial_coeff hn hd hdn c hc1,negG_other hd hdn]
  have hN:=neg_N_pos hn c hc1
  have hD:0<((n-d:ℕ):ℝ):=by exact_mod_cast (show 0< n-d by omega)
  have hdR:(2:ℝ)≤ d:=by exact_mod_cast hd
  have hE:0<(d:ℝ)-negLambda n:=by unfold negLambda;linarith [neg_eps_pos (show 2≤ n by omega)]
  unfold negTerm
  field_simp
  ring

theorem neg_tail_full {n:ℕ}(hn:3≤ n):
    ∑d∈Ico 2 n,negTerm n d=negTailSum n:=by
  unfold negTailSum
  have he:n=n-1+1:=by omega
  conv_lhs=>rw [he,sum_Ico_succ_top (by omega)]
  have hZ:negTerm n (n-1)=0:=by unfold negTerm;rw [show n-(n-1)-1=0 by omega];simp
  rw [←he,hZ,add_zero]

theorem neg_trial_quad_upper {n:ℕ}(hn:3≤ n)(c:ℝ)(hc:0≤ c)(hc1:c< 1):
    pairEnergy c (negTrial n c)-negLambda n*pairNorm (negTrial n c)≤ negA n c:=by
  have hN:=neg_N_pos hn c hc1
  have hT:0≤ negT n c:=by unfold negT;positivity
  have h:=augmented_trial_upper hn c (negLambda n) (negT n c) hc hT
    (negG n c) (negG_nonneg hn c hc hc1) (negG_one n c)
  have hs:(∑d∈Ico 2 n,(((n-d:ℕ):ℝ)*((d:ℝ)-negLambda n)*(negG n c d)^2+
      2*(-c+negT n c*((d:ℝ)-negLambda n-c*((n-d:ℕ):ℝ)))*negG n c d))=
      -(c*(1+c)/negDen n c)^2*negTailSum n:=by
    rw [←neg_tail_full hn,mul_sum]
    apply sum_congr rfl
    intro d hd
    exact neg_trial_term hn (mem_Ico.mp hd).1 (mem_Ico.mp hd).2 c hc1
  rw [hs] at h
  have he:(n:ℝ)-1-c-negLambda n=negDen n c:=by unfold negLambda negDen;ring
  rw [he] at h
  have hB:((n:ℝ)-2)*(negT n c)^2*negDen n c-2*negT n c*c*((n:ℝ)-2)=
      -((n:ℝ)-2)*c^2/negDen n c:=by unfold negT;field_simp;ring
  unfold negA
  change pairEnergy c (negTrial n c)-negLambda n*pairNorm (negTrial n c)≤_
  change pairEnergy c (negTrial n c)-negLambda n*pairNorm (negTrial n c)≤_ at h
  unfold negLambda at h ⊢
  apply le_trans h
  apply le_of_eq
  linear_combination hB

theorem pairEnergy_antitone {n:ℕ}(c d:ℝ)(h:c≤ d)(v:PairState n→ℝ)(hv:∀p,0≤ v p):
    pairEnergy d v≤ pairEnergy c v:=by
  unfold pairEnergy
  apply sum_le_sum
  intro p hp
  apply sum_le_sum
  intro k hk
  unfold pairWeight
  split_ifs
  · have hh:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (hv p)) (hv (pairFlip p k))
    linarith
  · exact le_rfl

end
end Pancake
