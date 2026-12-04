module
public import UnanimousPatterns
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Tactic.FieldSimp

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

abbrev OddWord (m k:ℕ) := Word (2*m+1) k
def NoMajor {m k:ℕ}(z:OddWord m k):Prop := ∀ a:Fin k,count z a ≤ m
def Boundary {m k:ℕ}(z:OddWord m k):Prop := ∃ a:Fin k,count z a=m+1
instance {m k:ℕ}(z:OddWord m k):Decidable (NoMajor z) := by unfold NoMajor;infer_instance
instance {m k:ℕ}(z:OddWord m k):Decidable (Boundary z) := by unfold Boundary;infer_instance

def noMajorWithout {m k:ℕ}(z:OddWord m k)(i:Fin (2*m+1)):Prop := 
  ∀ a:Fin k,((mask z a).erase i).card ≤ m
instance {m k:ℕ}(z:OddWord m k)(i:Fin (2*m+1)):Decidable (noMajorWithout z i) := by
  unfold noMajorWithout;infer_instance

lemma odd_weight_no_tie (m:ℕ)(S:Finset (Fin (2*m+1))):
    majorWeight (2*m+1) S=if m < S.card then 1 else 0 := by
  unfold majorWeight
  by_cases h:m < S.card
  · simp [h,show 2*m+1 < 2*S.card by omega]
  · simp [h,show ¬2*m+1 < 2*S.card by omega,show 2*m+1≠2*S.card by omega]

lemma majorSign_none {m k:ℕ}(z:OddWord m k)(h:NoMajor z):majorSign z=0 := by
  unfold majorSign
  apply Finset.sum_eq_zero
  intro a ha
  rw [odd_weight_no_tie]
  change (if m < count z a then (1:ℝ) else 0)*_=0
  simp [show ¬m < count z a from Nat.not_lt.mpr (h a)]

lemma majorSign_some {m k:ℕ}(z:OddWord m k)(a:Fin k)(ha:m < count z a):
    majorSign z=(-1:ℝ)^((2*m+1)-count z a) := by
  unfold majorSign
  rw [Finset.sum_eq_single a]
  · rw [odd_weight_no_tie]
    change (if m < count z a then (1:ℝ) else 0)*_=_
    rw [ite_eq_left ha,one_mul];rfl
  · intro b hb hba
    have hp := count_pair_le z (Ne.symm hba)
    have hlt:¬m < count z b := by omega
    rw [odd_weight_no_tie]
    change (if m < count z b then (1:ℝ) else 0)*_=0
    simp [hlt]
  · simp

def oddSign {m k:ℕ}(z:OddWord m k):ℝ := 
  if NoMajor z then (-1:ℝ)^(m+1) else majorSign z

lemma oddSign_major {m k:ℕ}(z:OddWord m k)(a:Fin k)(ha:m < count z a):
    oddSign z=(-1:ℝ)^((2*m+1)-count z a) := by
  unfold oddSign
  rw [ite_eq_right (fun h => Nat.not_lt.mpr (h a) ha),majorSign_some z a ha]

lemma pow_sign_cases (n:ℕ):(-1:ℝ)^n=1∨(-1:ℝ)^n= -1 := by
  induction n with
  | zero => simp
  | succ n ih => 
    rcases ih with h|h <;> rw [pow_succ,h] <;> norm_num

lemma oddSign_cases {m k:ℕ}(z:OddWord m k):oddSign z=1∨oddSign z= -1 := by
  by_cases h:NoMajor z
  · rw [oddSign,ite_eq_left h];exact pow_sign_cases _
  · unfold NoMajor at h
    push Not at h
    obtain ⟨a,ha⟩ := h
    rw [oddSign_major z a ha]
    exact pow_sign_cases _

lemma card_of_size (n r:ℕ):
    (Finset.univ.filter (fun S:Finset (Fin n) => S.card=r)).card=Nat.choose n r := by
  have he:Finset.univ.filter (fun S:Finset (Fin n) => S.card=r)=
      (Finset.univ:Finset (Fin n)).powersetCard r := by
    ext S
    simp [Finset.mem_powersetCard]
  rw [he,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]

lemma boundary_mass {m k:ℕ}(hk:0 < k)(W:OddWord m k → ℝ)(hW:Vanish W):
    (∑ z,if Boundary z then W z else 0)=
      (-1:ℝ)^m*((2*m+1).choose (m+1):ℝ)*diag W := by
  classical
  have he:(∑ z,if Boundary z then W z else 0)=
      ∑ a:Fin k,∑ z,if count z a=m+1 then W z else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z hz
    by_cases h:Boundary z
    · obtain ⟨a,ha⟩ := h
      have hh:Boundary z := ⟨a,ha⟩
      rw [ite_eq_left hh,Finset.sum_eq_single a]
      · simp [ha]
      · intro b hb hba
        have hp := count_pair_le z (Ne.symm hba)
        have hne:count z b≠m+1 := by omega
        simp [hne]
      · simp
    · rw [ite_eq_right h]
      symm
      apply Finset.sum_eq_zero
      intro a ha
      simp [show count z a≠m+1 from fun h'  => h ⟨a,h'⟩]
  rw [he]
  have hs(a:Fin k):(∑ z,if count z a=m+1 then W z else 0)=
      (-1:ℝ)^m*((2*m+1).choose (m+1):ℝ)*W (fun _ => a) := by
    have hh := group_mask W a (fun S => if S.card=m+1 then (1:ℝ) else 0)
    have hf:(∑ z,if count z a=m+1 then W z else 0)=
        ∑ S:Finset (Fin (2*m+1)),(if S.card=m+1 then (1:ℝ) else 0)*patternSum W a S := by
      rw [←hh]
      apply Finset.sum_congr rfl
      intro z hz
      unfold count
      split_ifs <;> simp
    rw [hf]
    simp_rw [pattern_exact hk W hW]
    have hr:(∑ S:Finset (Fin (2*m+1)),(if S.card=m+1 then (1:ℝ) else 0)*
        ((-1:ℝ)^((2*m+1)-S.card)*W (fun _ => a)))=
        (∑ S:Finset (Fin (2*m+1)),if S.card=m+1 then (1:ℝ) else 0)*
          ((-1:ℝ)^m*W (fun _ => a)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro S hS
      by_cases hc:S.card=m+1
      · simp [hc,show 2*m+1-(m+1)=m by omega]
      · simp [hc]
    rw [hr]
    have hcard:(∑ S:Finset (Fin (2*m+1)),if S.card=m+1 then (1:ℝ) else 0)=
        ((2*m+1).choose (m+1):ℝ) := by
      rw [←Finset.sum_filter]
      simp [Finset.sum_const,card_of_size]
    rw [hcard]
    ring
  simp_rw [hs,←Finset.mul_sum]
  rfl

lemma delete_count {m k:ℕ}(z:OddWord m k):
    (∑ i:Fin (2*m+1),if noMajorWithout z i then (1:ℕ) else 0)=
      if NoMajor z then 2*m+1 else if Boundary z then m+1 else 0 := by
  classical
  by_cases h:NoMajor z
  · have ha(i:Fin (2*m+1)):noMajorWithout z i := by
      intro a
      exact Finset.card_erase_le.trans (h a)
    simp [h,ha]
  · have hm:∃ a:Fin k,m < count z a := by
      unfold NoMajor at h
      push Not at h
      exact h
    obtain ⟨a,ha⟩ := hm
    rw [ite_eq_right h]
    by_cases hb:count z a=m+1
    · rw [ite_eq_left (show Boundary z from ⟨a,hb⟩)]
      have hi(i:Fin (2*m+1)):noMajorWithout z i↔z i=a := by
        constructor
        · intro hn
          by_contra hna
          have hnot:i∉mask z a := by simp [mask_mem,hna]
          have hp := hn a
          rw [Finset.erase_eq_of_notMem hnot] at hp
          change count z a ≤ m at hp
          omega
        · intro hia b
          by_cases hba:b=a
          · subst b
            rw [Finset.card_erase_of_mem ((mask_mem z a i).mpr hia)]
            change count z a-1 ≤ m
            omega
          · have hp := count_pair_le z (Ne.symm hba)
            exact Finset.card_erase_le.trans (by change count z b ≤ m;omega)
      simp_rw [hi]
      rw [←Finset.sum_filter]
      simpa [mask,count] using hb
    · have hn:¬Boundary z := by
        rintro ⟨b,hb'⟩
        by_cases hba:b=a
        · subst b;exact hb hb'
        · have hp := count_pair_le z (Ne.symm hba)
          omega
      rw [ite_eq_right hn]
      apply Finset.sum_eq_zero
      intro i hi
      have hnot:¬noMajorWithout z i := by
        intro h'
        have hj := h' a
        by_cases hm:i∈mask z a
        · rw [Finset.card_erase_of_mem hm] at hj
          change count z a-1 ≤ m at hj
          omega
        · rw [Finset.erase_eq_of_notMem hm] at hj
          change count z a ≤ m at hj
          omega
      simp [hnot]

lemma central_choose (m:ℕ):
    (m+1)*(2*m+1).choose (m+1)=(2*m+1)*(2*m).choose m  := by
  have h := Nat.choose_mul_succ_eq (2*m) m
  have hs:(2*m+1).choose (m+1)=(2*m+1).choose m := by
    simpa [show 2*m+1-m=m+1 by omega] using
      (Nat.choose_symm (show m ≤ 2*m+1 by omega))
  rw [hs]
  rw [show 2*m+1-m=m+1 by omega] at h
  simpa only [Nat.mul_comm] using h.symm

lemma no_boundary_overlap {m k:ℕ}(z:OddWord m k)(h:NoMajor z):¬Boundary z := by
  rintro ⟨a,ha⟩
  have hp := h a
  omega

theorem noMajor_mass {m k:ℕ}(hk:0 < k)(W:OddWord m k → ℝ)(hW:Vanish W):
    (∑ z,if NoMajor z then W z else 0)=
      (-1:ℝ)^(m+1)*((2*m).choose m:ℝ)*diag W := by
  have hz(i:Fin (2*m+1)):(∑ z,if noMajorWithout z i then W z else 0)=0 := by
    apply insensitive_vanish hk W hW i (fun z => noMajorWithout z i)
    intro z a
    unfold noMajorWithout
    simp_rw [mask_erase_update]
  have hs:(∑ i:Fin (2*m+1),∑ z,if noMajorWithout z i then W z else 0)=0 := by simp [hz]
  rw [Finset.sum_comm] at hs
  have he(z:OddWord m k):
      (∑ i:Fin (2*m+1),if noMajorWithout z i then W z else 0)=
      ((2*m+1:ℕ):ℝ)*(if NoMajor z then W z else 0)+
      ((m+1:ℕ):ℝ)*(if Boundary z then W z else 0) := by
    have hh:(∑ i:Fin (2*m+1),if noMajorWithout z i then W z else 0)=
        (↑(∑ i:Fin (2*m+1),if noMajorWithout z i then (1:ℕ) else 0):ℝ)*W z := by
      push_cast
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases h:noMajorWithout z i <;> simp [h]
    rw [hh,delete_count]
    by_cases h:NoMajor z
    · simp [h,no_boundary_overlap z h]
    · by_cases hb:Boundary z <;> simp [h,hb]
  simp_rw [he,Finset.sum_add_distrib,←Finset.mul_sum,boundary_mass hk W hW] at hs
  have hc:((m+1:ℕ):ℝ)*((2*m+1).choose (m+1):ℝ)=
      ((2*m+1:ℕ):ℝ)*((2*m).choose m:ℝ) := by exact_mod_cast central_choose m
  have heq:(0:ℝ) < ((2*m+1:ℕ):ℝ) := by positivity
  rw [pow_succ]
  have hrewrite:((m+1:ℕ):ℝ)*((-1:ℝ)^m*((2*m+1).choose (m+1):ℝ)*diag W)=
      ((2*m+1:ℕ):ℝ)*((-1:ℝ)^m*((2*m).choose m:ℝ)*diag W) := by
    calc
      _ = ((m+1:ℕ):ℝ)*((2*m+1).choose (m+1):ℝ)*((-1:ℝ)^m*diag W) := by ring
      _ = _ := by rw [hc];ring
  rw [hrewrite,←mul_add] at hs
  have hsum := (mul_eq_zero.mp hs).resolve_left heq.ne'
  linarith

def central (m:ℕ):ℝ := ((2*m).choose m:ℝ)
def M (m:ℕ):ℝ := (half (2*m+1):ℝ)
def capacity (m:ℕ):ℝ := M m+central m
def ceiling (m:ℕ):ℝ := 2*M m/capacity m

lemma M_pos (m:ℕ):0 < M m := by unfold M half;positivity
lemma capacity_pos (m:ℕ):0 < capacity m := by
  unfold capacity central
  exact add_pos_of_pos_of_nonneg (M_pos m) (Nat.cast_nonneg _)
lemma ceiling_pos (m:ℕ):0 < ceiling m := by unfold ceiling;exact div_pos (mul_pos (by norm_num) (M_pos m)) (capacity_pos m)
lemma ceiling_gt_one {m:ℕ}(hm:0 < m):1 < ceiling m := by
  have hc:central m < M m := by
    unfold central M half
    have hs:2*m+1-1=2*m := by omega
    rw [hs]
    exact_mod_cast Nat.choose_lt_two_pow (2*m) m (by omega)
  unfold ceiling
  apply (lt_div_iff₀ (capacity_pos m)).mpr
  unfold capacity
  linarith

theorem odd_pattern_identity {m k:ℕ}(hk:0 < k)(W:OddWord m k → ℝ)(hW:Vanish W):
    ∑ z,oddSign z*W z=capacity m*diag W := by
  have he(z:OddWord m k):oddSign z*W z=
      majorSign z*W z+(-1:ℝ)^(m+1)*(if NoMajor z then W z else 0) := by
    unfold oddSign
    by_cases h:NoMajor z <;> simp [h,majorSign_none z]
  simp_rw [he,Finset.sum_add_distrib,←Finset.mul_sum,
    major_pattern_identity (by omega) hk W hW,noMajor_mass hk W hW]
  unfold capacity M central
  have hs:(-1:ℝ)^(m+1)*(-1:ℝ)^(m+1)=1 := by rw [←mul_pow];norm_num
  calc
    _ = (half (2*m+1):ℝ)*diag W+
      ((-1:ℝ)^(m+1)*(-1:ℝ)^(m+1))*((2*m).choose m:ℝ)*diag W := by ring
    _ = _  := by rw [hs,one_mul];ring

def errPlus {m k:ℕ}(P:Behavior (2*m+1) k):ℝ := 
  ∑ z,if oddSign z= -1 then avgPlus P z else 0
def errMinus {m k:ℕ}(P:Behavior (2*m+1) k):ℝ := 
  ∑ z,if oddSign z=1 then avgMinus P z else 0
def err {m k:ℕ}(P:Behavior (2*m+1) k):ℝ := errPlus P+errMinus P

lemma err_nonneg {m k:ℕ}(P:Behavior (2*m+1) k):0 ≤ err P := by
  unfold err errPlus errMinus
  apply add_nonneg <;> apply Finset.sum_nonneg <;> intro z hz
  · split_ifs;exact avgPlus_nonneg P z;norm_num
  · split_ifs;exact avgMinus_nonneg P z;norm_num

/-- Exact signed score/error identity, not just an upper bound. -/
theorem odd_score_error {m k:ℕ}(hk:0 < k)(P:Behavior (2*m+1) k):
    score P=ceiling m*(1-err P) := by
  have h1 := odd_pattern_identity hk (delta P) (delta_vanish P)
  have he(z:OddWord m k):oddSign z*delta P z=
      avgPlus P z+avgMinus P z-
        2*((if oddSign z= -1 then avgPlus P z else 0)+
          (if oddSign z=1 then avgMinus P z else 0)) := by
    rcases oddSign_cases z with h|h <;> simp [h,delta] <;> norm_num <;> ring
  simp_rw [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
    avgPlus_norm (by omega) P,avgMinus_norm (by omega) P] at h1
  rw [Finset.sum_add_distrib] at h1
  have heq:2-2*err P=capacity m*diag (delta P) := by unfold err errPlus errMinus;linarith
  rw [score_delta]
  unfold ceiling M
  have hn:(capacity m)≠0 := (capacity_pos m).ne'
  field_simp [hn]
  nlinarith [congrArg (fun x:ℝ => x*(half (2*m+1):ℝ)) heq]

theorem odd_ns_upper {m k:ℕ}(hk:0 < k)(P:Behavior (2*m+1) k):
    score P ≤ ceiling m := by
  rw [odd_score_error hk]
  nlinarith [err_nonneg P,ceiling_pos m]

#print axioms odd_pattern_identity
#print axioms odd_score_error
#print axioms odd_ns_upper
end UnanimousNS
