module
public import UnanimousOdd
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace UnanimousNS
open scoped BigOperators
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false

/-- Doubled closed integer magnitude for the ternary saturation array.
For m=1 omitted the two middle-boundary terms; for m>=2 this is exactly
the binomial unrolling of the majority-layer recursion. -/
def mag (m s t:ℕ):ℝ := 
  if t=0 then if m=1 then 1 else (2*s+1:ℕ) else
    if t=1∧m≠1 then 2 else 0

lemma mag_nonneg (m s t:ℕ):0 ≤ mag m s t := by
  unfold mag;split_ifs <;> positivity

lemma mag_zero_ge (m s t:ℕ)(h:2 ≤ t):mag m s t=0 := by
  simp [mag,show t≠0 by omega,show t≠1 by omega]

lemma mag_zero (m:ℕ):mag m 0 0=1 := by
  by_cases h:m=1 <;> simp [mag,h]

lemma mag_boundary (m:ℕ)(hm:0 < m):mag m 0 m=0 := by
  by_cases h:m=1
  · simp [mag,h]
  · simp [mag,hm.ne',h]

lemma mag_positive (m s:ℕ):0 < mag m s 0 := by
  unfold mag
  simp only [ite_true]
  split_ifs <;> positivity

lemma mag_recur (m s t:ℕ):mag m (s+1) t=mag m s t+mag m s (t+1) := by
  by_cases h:t=0
  · subst t
    by_cases hm:m=1 <;> simp [mag,hm,Nat.cast_add,Nat.cast_mul] <;> ring
  · by_cases h1:t=1
    · subst t
      by_cases hm:m=1 <;> simp [mag,hm]
    · have ht:2 ≤ t := by omega
      rw [mag_zero_ge _ _ _ ht,mag_zero_ge _ _ _ ht,mag_zero_ge _ _ _ (by omega),add_zero]

def boundaryType (m a b c:ℕ):Prop := 
  (a=m∧b=m∧c=1)∨(a=m∧c=m∧b=1)∨(b=m∧c=m∧a=1)
instance (m a b c:ℕ):Decidable (boundaryType m a b c) := by unfold boundaryType;infer_instance

def majVal (m a b c:ℕ):ℝ := 
  (-1:ℝ)^(b+c)*(mag m (a-m-1) b+mag m (a-m-1) c)

lemma maj_swap (m a b c:ℕ):majVal m a b c=majVal m a c b := by
  simp [majVal,add_comm]

def weight3 (m a b c:ℕ):ℝ := 
  if m < a then majVal m a b c else
  if m < b then majVal m b a c else
  if m < c then majVal m c a b else
  if boundaryType m a b c then 2*(-1:ℝ)^(m+1) else 0

lemma boundary_swap12 (m a b c:ℕ):boundaryType m a b c↔boundaryType m b a c := by
  unfold boundaryType
  aesop
lemma boundary_swap23 (m a b c:ℕ):boundaryType m a b c↔boundaryType m a c b := by
  unfold boundaryType
  aesop

lemma weight_swap12 {m a b c:ℕ}(h:a+b+c=2*m+1):
    weight3 m a b c=weight3 m b a c := by
  unfold weight3
  by_cases ha:m < a
  · have hb:¬m < b := by omega
    simp [ha,hb]
  · by_cases hb:m < b
    · simp [ha,hb]
    · by_cases hc:m < c
      · simp [ha,hb,hc,maj_swap m c a b]
      · simp [ha,hb,hc,boundary_swap12]

lemma weight_swap23 {m a b c:ℕ}(h:a+b+c=2*m+1):
    weight3 m a b c=weight3 m a c b := by
  unfold weight3
  by_cases ha:m < a
  · simp [ha,maj_swap]
  · by_cases hb:m < b
    · have hc:¬m < c := by omega
      simp [ha,hb,hc]
    · by_cases hc:m < c
      · simp [ha,hb,hc]
      · simp [ha,hb,hc,boundary_swap23]

/-- The ternary closed weights have exact zero sum over the three
extensions of every predecessor count vector. This is the all-m
arithmetic certificate behind an actual nonsignaling table. -/
lemma weight_marginal_max {m p q r:ℕ}(hm:0 < m)(h:p+q+r=2*m)
    (hq:q ≤ p)(hr:r ≤ p):
    weight3 m (p+1) q r+weight3 m p (q+1) r+weight3 m p q (r+1)=0 := by
  by_cases hpm:p < m
  · have h1:¬boundaryType m (p+1) q r := by unfold boundaryType;omega
    have h2:¬boundaryType m p (q+1) r := by unfold boundaryType;omega
    have h3:¬boundaryType m p q (r+1) := by unfold boundaryType;omega
    simp [weight3,show ¬m < p+1 by omega,show ¬m < q+1 by omega,
      show ¬m < r+1 by omega,show ¬m < p by omega,show ¬m < q by omega,
      show ¬m < r by omega,h1,h2,h3]
  · by_cases he:p=m
    · subst p
      by_cases hqm:q=m
      · subst q
        have hre:r=0 := by omega
        subst r
        have hbound:boundaryType m m m 1 := by simp [boundaryType]
        have hs:¬m < 1 := by omega
        simp only [weight3,show m < m+1 by omega,ite_true,lt_irrefl,ite_false,
          show ¬m < 0 by omega,hs,hbound,majVal,add_zero,
          show m+1-m-1=0 by omega,mag_zero,mag_boundary m hm]
        simp [mag_boundary,hm,pow_succ]
        ring
      · by_cases hrm:r=m
        · subst r
          have hqe:q=0 := by omega
          subst q
          have hbound:boundaryType m m 1 m := by simp [boundaryType]
          have hs:¬m < 1 := by omega
          simp only [weight3,show m < m+1 by omega,ite_true,lt_irrefl,ite_false,
            show ¬m < 0 by omega,hs,hbound,majVal,zero_add,
            show m+1-m-1=0 by omega,mag_zero,mag_boundary m hm]
          simp [pow_succ]
          ring
        · have hq0:0 < q := by omega
          have hr0:0 < r := by omega
          have hqm':q < m := by omega
          have hrm':r < m := by omega
          have hm2:2 ≤ m := by omega
          have hqrm:q+r=m := by omega
          have hBq:boundaryType m m (q+1) r↔r=1 := by unfold boundaryType;omega
          have hBr:boundaryType m m q (r+1)↔q=1 := by unfold boundaryType;omega
          have hmagq:mag m 0 q=if q=1 then 2 else 0 := by
            simp [mag,hq0.ne',show m≠1 by omega]
          have hmagr:mag m 0 r=if r=1 then 2 else 0 := by
            simp [mag,hr0.ne',show m≠1 by omega]
          simp only [weight3,show m < m+1 by omega,ite_true,lt_irrefl,ite_false,
            show ¬m < q+1 by omega,show ¬m < r+1 by omega,
            show ¬m < q by omega,show ¬m < r by omega,hBq,hBr,majVal,hqrm,
            show m+1-m-1=0 by omega,hmagq,hmagr,pow_succ]
          split_ifs <;> ring
    · have hg:m < p := by omega
      have hp1:m < p+1 := by omega
      let s := p-m-1
      have hs:p+1-m-1=s+1 := by unfold s;omega
      simp only [weight3,hg,hp1,ite_true,majVal,hs]
      change (-1:ℝ)^(q+r)*(mag m (s+1) q+mag m (s+1) r)+
        (-1:ℝ)^(q+1+r)*(mag m s (q+1)+mag m s r)+
        (-1:ℝ)^(q+(r+1))*(mag m s q+mag m s (r+1))=0
      rw [show q+1+r=q+r+1 by omega,show q+(r+1)=q+r+1 by omega,pow_succ]
      simp_rw [mag_recur]
      ring

theorem weight_marginal {m p q r:ℕ}(hm:0 < m)(h:p+q+r=2*m):
    weight3 m (p+1) q r+weight3 m p (q+1) r+weight3 m p q (r+1)=0 := by
  by_cases hp:q ≤ p∧r ≤ p
  · exact weight_marginal_max hm h hp.1 hp.2
  · by_cases hq:p ≤ q∧r ≤ q
    · have hh := weight_marginal_max (p := q) (q := p) (r := r) hm (by omega) hq.1 hq.2
      rw [weight_swap12 (by omega : q+1+p+r=2*m+1),
        weight_swap12 (by omega : q+(p+1)+r=2*m+1),
        weight_swap12 (by omega : q+p+(r+1)=2*m+1)] at hh
      linarith
    · have hrp:p ≤ r := by omega
      have hrq:q ≤ r := by omega
      have hh := weight_marginal_max (p := r) (q := q) (r := p) hm (by omega) hrq hrp
      -- swap first/third through adjacent transpositions.
      have hswap (a b c:ℕ)(ht:a+b+c=2*m+1):weight3 m a b c=weight3 m c b a := by
        rw [weight_swap12 ht,weight_swap23 (by omega : b+a+c=2*m+1),
          weight_swap12 (by omega : b+c+a=2*m+1)]
      rw [hswap _ _ _ (by omega : r+1+q+p=2*m+1),
        hswap _ _ _ (by omega : r+(q+1)+p=2*m+1),
        hswap _ _ _ (by omega : r+q+(p+1)=2*m+1)] at hh
      linarith

def ternaryRaw (m:ℕ)(z:OddWord m 3):ℝ := weight3 m (count z 0) (count z 1) (count z 2)

lemma count_erase_sum {m:ℕ}(z:OddWord m 3)(i:Fin (2*m+1)):
    (∑ a:Fin 3,((mask z a).erase i).card)=2*m := by
  have he(a:Fin 3):(mask z a).erase i=(Finset.univ.erase i).filter (fun j => z j=a) := by
    ext j;simp [mask,and_comm]
  simp_rw [he]
  have hh := Finset.card_eq_sum_card_fiberwise (f := z)
    (s := Finset.univ.erase i) (t := Finset.univ) (by intro j hj;simp)
  rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin] at hh
  simpa [show 2*m+1-1=2*m by omega] using hh.symm

lemma count_updated {n k:ℕ}(z:Word n k)(i:Fin n)(a b:Fin k):
    count (Function.update z i b) a=((mask z a).erase i).card+
      (if b=a then 1 else 0) := by
  unfold count
  rw [mask_update]
  by_cases h:b=a
  · rw [ite_eq_left h,Finset.card_insert_of_notMem (by simp),ite_eq_left h]
  · simp [h]

theorem ternaryRaw_vanish {m:ℕ}(hm:0 < m):Vanish (ternaryRaw m) := by
  intro i z
  let p := ((mask z 0).erase i).card
  let q := ((mask z 1).erase i).card
  let r := ((mask z 2).erase i).card
  have h := count_erase_sum z i
  simp only [Fin.sum_univ_three] at h
  change p+q+r=2*m at h
  unfold ternaryRaw
  simp_rw [count_updated]
  simp only [Fin.sum_univ_three]
  change weight3 m (p+1) q r+weight3 m p (q+1) r+weight3 m p q (r+1)=0
  exact weight_marginal hm h

lemma ternaryRaw_diag_pos (m:ℕ)(hm:0 < m):
    0 < ternaryRaw m (fun _ => 0) := by
  have h0:count (fun _ :Fin (2*m+1) =>  (0:Fin 3)) 0=2*m+1 := by simp [count,mask]
  have h1:count (fun _ :Fin (2*m+1) =>  (0:Fin 3)) 1=0 := by simp [count,mask]
  have h2:count (fun _ :Fin (2*m+1) =>  (0:Fin 3)) 2=0 := by simp [count,mask]
  unfold ternaryRaw
  rw [h0,h1,h2,weight3,ite_eq_left (by omega : m < 2*m+1)]
  simp [majVal]
  exact mag_positive _ _

lemma ternaryRaw_sign (m:ℕ)(z:OddWord m 3):
    0 ≤ oddSign z*ternaryRaw m z := by
  let p := count z 0
  let q := count z 1
  let r := count z 2
  have h := count_total z
  simp only [Fin.sum_univ_three] at h
  change p+q+r=2*m+1 at h
  have hsq(t:ℕ):(-1:ℝ)^t*(-1:ℝ)^t=1 := by rw [←mul_pow];norm_num
  by_cases hp:m < p
  · rw [oddSign_major z 0 hp]
    change 0 ≤ (-1:ℝ)^(2*m+1-p)*weight3 m p q r
    rw [weight3,ite_eq_left hp,majVal,show 2*m+1-p=q+r by omega,←mul_assoc,hsq,one_mul]
    exact add_nonneg (mag_nonneg _ _ _) (mag_nonneg _ _ _)
  · by_cases hq:m < q
    · rw [oddSign_major z 1 hq]
      change 0 ≤ (-1:ℝ)^(2*m+1-q)*weight3 m p q r
      rw [weight3,ite_eq_right hp,ite_eq_left hq,majVal,show 2*m+1-q=p+r by omega,←mul_assoc,hsq,one_mul]
      exact add_nonneg (mag_nonneg _ _ _) (mag_nonneg _ _ _)
    · by_cases hr:m < r
      · rw [oddSign_major z 2 hr]
        change 0 ≤ (-1:ℝ)^(2*m+1-r)*weight3 m p q r
        rw [weight3,ite_eq_right hp,ite_eq_right hq,ite_eq_left hr,majVal,
          show 2*m+1-r=p+q by omega,←mul_assoc,hsq,one_mul]
        exact add_nonneg (mag_nonneg _ _ _) (mag_nonneg _ _ _)
      · have hn:NoMajor z := by
          intro a
          fin_cases a
          · exact Nat.le_of_not_gt hp
          · exact Nat.le_of_not_gt hq
          · exact Nat.le_of_not_gt hr
        rw [oddSign,ite_eq_left hn]
        change 0 ≤ (-1:ℝ)^(m+1)*weight3 m p q r
        simp only [weight3,ite_eq_right hp,ite_eq_right hq,ite_eq_right hr]
        by_cases hb:boundaryType m p q r
        · rw [ite_eq_left hb]
          rw [show (-1:ℝ)^(m+1)*(2*(-1:ℝ)^(m+1))=
              2*((-1:ℝ)^(m+1)*(-1:ℝ)^(m+1)) by ring,hsq,mul_one]
          norm_num
        · simp [hb]

#print axioms weight_marginal
#print axioms ternaryRaw_vanish
#print axioms ternaryRaw_sign
end UnanimousNS
