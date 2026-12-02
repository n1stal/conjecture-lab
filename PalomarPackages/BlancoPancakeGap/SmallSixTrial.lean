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
set_option maxHeartbeats 3000000

def rectTrial {n:ℕ}(v:ℕ→ℕ→ℝ)(p:PairState n):ℝ:=v p.a.val p.b.val

def rectTarget (v:ℕ→ℕ→ℝ)(a b k:ℕ):ℝ:=
  if b≤ k then v (k-b) (k-a) else if a≤ k then v (k-a) b else v a b

def rectWeight (c:ℝ)(a b k:ℕ):ℝ:=if a≤ k∧k< b then c else 1

theorem rectTrial_norm {n:ℕ}(v:ℕ→ℕ→ℝ):
    pairNorm (rectTrial (n:=n) v)=∑d∈Ico 1 n,∑a∈range (n-d),(v a (a+d))^2:=by
  unfold pairNorm rectTrial
  have h(p:PairState n):p.a.val+pairGap p=p.b.val:=by
    unfold pairGap
    have hh:=pair_lt p
    omega
  simp_rw [←h]
  exact sum_pair_coords (fun a d=>(v a (a+d))^2)

theorem rectTrial_flip {n:ℕ}(v:ℕ→ℕ→ℝ)(p:PairState n)(k:Fin n):
    rectTrial v (pairFlip p k)=rectTarget v p.a.val p.b.val k.val:=by
  unfold rectTarget rectTrial
  by_cases hb:p.b.val≤ k.val
  · rw [ite_eq_left hb]
    obtain ⟨ha,hb⟩:=pairFlip_both p k hb
    rw [ha,hb]
  · rw [ite_eq_right hb]
    by_cases ha:p.a.val≤ k.val
    · rw [ite_eq_left ha]
      obtain ⟨ha',hb'⟩:=pairFlip_cross p k ⟨ha,lt_of_not_ge hb⟩
      rw [ha',hb']
    · rw [ite_eq_right ha,pairFlip_neither p k (lt_of_not_ge ha)]

theorem rectTrial_energy {n:ℕ}(c:ℝ)(v:ℕ→ℕ→ℝ):
    pairEnergy c (rectTrial (n:=n) v)=∑d∈Ico 1 n,∑a∈range (n-d),
      ∑ k:Fin n,((v a (a+d))^2-rectWeight c a (a+d) k.val*v a (a+d)*rectTarget v a (a+d) k.val):=by
  unfold pairEnergy
  simp_rw [rectTrial_flip,rectTrial,pairWeight,pairCross]
  have h(p:PairState n):p.a.val+pairGap p=p.b.val:=by
    unfold pairGap
    have hh:=pair_lt p
    omega
  simp_rw [←h]
  exact sum_pair_coords (fun a d=>∑ k:Fin n,((v a (a+d))^2-
    (if a≤ k.val∧k.val< a+d then c else 1)*v a (a+d)*rectTarget v a (a+d) k.val))

def smallTrial2 (a b:ℕ):ℝ:=match a,b with
  | 0,1 => 10
  | _,_ => 0

theorem smallNatural2: (27/50:ℝ)≤ beta2 2:=by
  apply beta2_of_real_lower (by decide)
  intro x
  have he:realEnergy x-(27/50:ℝ)*realNorm x=
      ((23/50:ℝ))*(x 0+(50/23:ℝ)*x 1)^2+
      ((329/1150:ℝ))*(x 1)^2:=by
    unfold realEnergy realNorm thresholdSum
    simp [Fin.sum_univ_succ]
    ring
  have h:0≤ realEnergy x-(27/50:ℝ)*realNorm x:=by rw [he];positivity
  linarith

theorem smallPair2:∃v:PairState 2→ℝ,0< pairNorm v∧pairEnergy (1/2) v< beta2 2*pairNorm v:=by
  let v:PairState 2→ℝ:=rectTrial smallTrial2
  have hn:0< pairNorm v:=by
    unfold v
    rw [rectTrial_norm]
    norm_num [Finset.sum_Ico_eq_sum_range,Finset.sum_range_succ,smallTrial2]
  have hE:pairEnergy (1/2) v<(27/50:ℝ)*pairNorm v:=by
    unfold v
    rw [rectTrial_energy,rectTrial_norm]
    norm_num [Finset.sum_Ico_eq_sum_range,Finset.sum_range_succ,Fin.sum_univ_succ,smallTrial2,rectWeight,rectTarget]
  exact ⟨v,hn,hE.trans_le (mul_le_mul_of_nonneg_right smallNatural2 hn.le)⟩

def smallTrial3 (a b:ℕ):ℝ:=match a,b with
  | 0,1 => 7
  | 0,2 => 3
  | 1,2 => 6
  | _,_ => 0

theorem smallNatural3: (63/100:ℝ)≤ beta2 3:=by
  apply beta2_of_real_lower (by decide)
  intro x
  have he:realEnergy x-(63/100:ℝ)*realNorm x=
      ((37/100:ℝ))*(x 0+(100/37:ℝ)*x 2)^2+
      ((237/100:ℝ))*(x 1+(100/237:ℝ)*x 2)^2+
      ((215153/876900:ℝ))*(x 2)^2:=by
    unfold realEnergy realNorm thresholdSum
    simp [Fin.sum_univ_succ]
    ring
  have h:0≤ realEnergy x-(63/100:ℝ)*realNorm x:=by rw [he];positivity
  linarith

theorem smallPair3:∃v:PairState 3→ℝ,0< pairNorm v∧pairEnergy (1/2) v< beta2 3*pairNorm v:=by
  let v:PairState 3→ℝ:=rectTrial smallTrial3
  have hn:0< pairNorm v:=by
    unfold v
    rw [rectTrial_norm]
    norm_num [Finset.sum_Ico_eq_sum_range,Finset.sum_range_succ,smallTrial3]
  have hE:pairEnergy (1/2) v<(63/100:ℝ)*pairNorm v:=by
    unfold v
    rw [rectTrial_energy,rectTrial_norm]
    norm_num [Finset.sum_Ico_eq_sum_range,Finset.sum_range_succ,Fin.sum_univ_succ,smallTrial3,rectWeight,rectTarget]
  exact ⟨v,hn,hE.trans_le (mul_le_mul_of_nonneg_right smallNatural3 hn.le)⟩

def smallTrial4 (a b:ℕ):ℝ:=match a,b with
  | 0,1 => 6
  | 0,2 => 3
  | 1,2 => 5
  | 0,3 => 2
  | 1,3 => 2
  | 2,3 => 5
  | _,_ => 0

theorem smallNatural4: (7/10:ℝ)≤ beta2 4:=by
  apply beta2_of_real_lower (by decide)
  intro x
  have he:realEnergy x-(7/10:ℝ)*realNorm x=
      ((3/10:ℝ))*(x 0+(10/3:ℝ)*x 3)^2+
      ((13/10:ℝ))*(x 1+(10/13:ℝ)*x 2+(10/13:ℝ)*x 3)^2+
      ((329/130:ℝ))*(x 2+(30/329:ℝ)*x 3)^2+
      ((1741/9870:ℝ))*(x 3)^2:=by
    unfold realEnergy realNorm thresholdSum
    simp [Fin.sum_univ_succ]
    ring
  have h:0≤ realEnergy x-(7/10:ℝ)*realNorm x:=by rw [he];positivity
  linarith

theorem smallPair4:∃v:PairState 4→ℝ,0< pairNorm v∧pairEnergy (1/2) v< beta2 4*pairNorm v:=by
  let v:PairState 4→ℝ:=rectTrial smallTrial4
  have hn:0< pairNorm v:=by
    unfold v
    rw [rectTrial_norm]
    norm_num [Finset.sum_Ico_eq_sum_range,Finset.sum_range_succ,smallTrial4]
  have hE:pairEnergy (1/2) v<(7/10:ℝ)*pairNorm v:=by
    unfold v
    rw [rectTrial_energy,rectTrial_norm]
    norm_num [Finset.sum_Ico_eq_sum_range,Finset.sum_range_succ,Fin.sum_univ_succ,smallTrial4,rectWeight,rectTarget]
  exact ⟨v,hn,hE.trans_le (mul_le_mul_of_nonneg_right smallNatural4 hn.le)⟩

def smallTrial5 (a b:ℕ):ℝ:=match a,b with
  | 0,1 => 15
  | 0,2 => 6
  | 1,2 => 14
  | 0,3 => 4
  | 1,3 => 4
  | 2,3 => 14
  | 0,4 => 4
  | 1,4 => 3
  | 2,4 => 4
  | 3,4 => 13
  | _,_ => 0

theorem smallNatural5: (3/4:ℝ)≤ beta2 5:=by
  apply beta2_of_real_lower (by decide)
  intro x
  have he:realEnergy x-(3/4:ℝ)*realNorm x=
      ((1/4:ℝ))*(x 0+(4/1:ℝ)*x 4)^2+
      ((5/4:ℝ))*(x 1+(4/5:ℝ)*x 3+(4/5:ℝ)*x 4)^2+
      ((13/4:ℝ))*(x 2+(4/13:ℝ)*x 3+(4/13:ℝ)*x 4)^2+
      ((817/260:ℝ))*(x 3+(-28/817:ℝ)*x 4)^2+
      ((453/3268:ℝ))*(x 4)^2:=by
    unfold realEnergy realNorm thresholdSum
    simp [Fin.sum_univ_succ]
    ring
  have h:0≤ realEnergy x-(3/4:ℝ)*realNorm x:=by rw [he];positivity
  linarith

theorem smallPair5:∃v:PairState 5→ℝ,0< pairNorm v∧pairEnergy (1/2) v< beta2 5*pairNorm v:=by
  let v:PairState 5→ℝ:=rectTrial smallTrial5
  have hn:0< pairNorm v:=by
    unfold v
    rw [rectTrial_norm]
    norm_num [Finset.sum_Ico_eq_sum_range,Finset.sum_range_succ,smallTrial5]
  have hE:pairEnergy (1/2) v<(3/4:ℝ)*pairNorm v:=by
    unfold v
    rw [rectTrial_energy,rectTrial_norm]
    norm_num [Finset.sum_Ico_eq_sum_range,Finset.sum_range_succ,Fin.sum_univ_succ,smallTrial5,rectWeight,rectTarget]
  exact ⟨v,hn,hE.trans_le (mul_le_mul_of_nonneg_right smallNatural5 hn.le)⟩

def smallTrial6 (a b:ℕ):ℝ:=match a,b with
  | 0,1 => 45
  | 0,2 => 14
  | 1,2 => 42
  | 0,3 => 11
  | 1,3 => 11
  | 2,3 => 42
  | 0,4 => 10
  | 1,4 => 8
  | 2,4 => 11
  | 3,4 => 42
  | 0,5 => 9
  | 1,5 => 6
  | 2,5 => 7
  | 3,5 => 10
  | 4,5 => 41
  | _,_ => 0

theorem smallNatural6: (1583/2000:ℝ)≤ beta2 6:=by
  apply beta2_of_real_lower (by decide)
  intro x
  have he:realEnergy x-(1583/2000:ℝ)*realNorm x=
      ((417/2000:ℝ))*(x 0+(2000/417:ℝ)*x 5)^2+
      ((2417/2000:ℝ))*(x 1+(2000/2417:ℝ)*x 4+(2000/2417:ℝ)*x 5)^2+
      ((4417/2000:ℝ))*(x 2+(2000/4417:ℝ)*x 3+(2000/4417:ℝ)*x 4+(2000/4417:ℝ)*x 5)^2+
      ((33177889/8834000:ℝ))*(x 3+(4834000/33177889:ℝ)*x 4+(4834000/33177889:ℝ)*x 5)^2+
      ((617230538496321/160381915426000:ℝ))*(x 4+(-57736752574000/617230538496321:ℝ)*x 5)^2+
      ((3203066632585682123/171590089701977238000:ℝ))*(x 5)^2:=by
    unfold realEnergy realNorm thresholdSum
    simp [Fin.sum_univ_succ]
    ring
  have h:0≤ realEnergy x-(1583/2000:ℝ)*realNorm x:=by rw [he];positivity
  linarith

theorem smallPair6:∃v:PairState 6→ℝ,0< pairNorm v∧pairEnergy (1/2) v< beta2 6*pairNorm v:=by
  let v:PairState 6→ℝ:=rectTrial smallTrial6
  have hn:0< pairNorm v:=by
    unfold v
    rw [rectTrial_norm]
    norm_num [Finset.sum_Ico_eq_sum_range,Finset.sum_range_succ,smallTrial6]
  have hE:pairEnergy (1/2) v<(1583/2000:ℝ)*pairNorm v:=by
    unfold v
    rw [rectTrial_energy,rectTrial_norm]
    norm_num [Finset.sum_Ico_eq_sum_range,Finset.sum_range_succ,Fin.sum_univ_succ,smallTrial6,rectWeight,rectTarget]
  exact ⟨v,hn,hE.trans_le (mul_le_mul_of_nonneg_right smallNatural6 hn.le)⟩

theorem pair6_small_negative {n:ℕ}(hn:2≤ n)(hN:n≤ 6):
    ∃v:PairState n→ℝ,0< pairNorm v∧pairEnergy (1/2) v< beta2 n*pairNorm v:=by
  interval_cases n
  · exact smallPair2
  · exact smallPair3
  · exact smallPair4
  · exact smallPair5
  · exact smallPair6
#print axioms pair6_small_negative
end
end Pancake
