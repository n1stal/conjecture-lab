module
public import ParityCounts
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
@[expose] public section
noncomputable section
set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false

open scoped BigOperators
namespace ExpectedPR
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

lemma nat_le_pow_two (d:ℕ) : d≤2^d := by
  induction d with
  | zero => decide
  | succ d ih =>
    have hp : 0< (2:ℕ)^d := pow_pos (by decide) _
    rw [pow_succ]
    omega

/-- Choose the least number of code bits; for d≥1 its cardinal lies
between d and 2d, strictly on the right. -/
theorem exists_k_bits (d:ℕ)(hd:0<d) :
    ∃ k:ℕ,d≤2^k ∧ 2^k<2*d := by
  let h : ∃ k:ℕ,d≤2^k := ⟨d,nat_le_pow_two d⟩
  let k := Nat.find h
  have hle : d≤2^k := Nat.find_spec h
  refine ⟨k,hle,?_⟩
  by_cases hk:k=0
  · rw [hk,pow_zero] at hle ⊢
    omega
  · have hlt : k-1<k := by omega
    have hm : ¬ d≤2^(k-1) := Nat.find_min h hlt
    have hp : 2^(k-1)<d := lt_of_not_ge hm
    have he : k=k-1+1 := by omega
    calc
      2^k=2^(k-1)*2 := by conv_lhs => rw [he,pow_succ]
      _ < 2*d := by omega

theorem data_of_perms {X Y A:Type} [Fintype A] [Nonempty A]
    (π:X→Y→(A≃A)) :
    ∃ k:ℕ,∃ P:Data X Y A k,P.perm=π ∧
      Fintype.card A≤2^k ∧ 2^k<2*Fintype.card A := by
  obtain ⟨k,h1,h2⟩ := exists_k_bits (Fintype.card A) Fintype.card_pos
  have hcard : Fintype.card A≤Fintype.card (Bits k) := by
    rw [bits_card]; exact h1
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let P : Data X Y A k :=
    ⟨e,Function.invFun e,Function.leftInverse_invFun e.injective,π⟩
  exact ⟨k,P,rfl,h1,h2⟩

section Repetition
variable {X Y A:Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable [Fintype A] [DecidableEq A] [Nonempty A] {k:ℕ}
variable (P:Data X Y A k)

def pSuccess : ℝ := successProbability (A:=A) (k:=k)

lemma success_pos : 0<pSuccess (A:=A) (k:=k) := by
  unfold pSuccess successProbability
  positivity

lemma success_le_one (P:Data X Y A k) : pSuccess (A:=A) (k:=k)≤1 := by
  have hinj : Function.Injective P.encode := fun a b h=>by
    have hh := congrArg P.decode h
    simpa only [P.left_inv] using hh
  have hcard : Fintype.card A≤2^k := by
    rw [←bits_card]
    exact Fintype.card_le_of_injective P.encode hinj
  unfold pSuccess successProbability
  apply (div_le_iff₀ (by positivity : 0<(2:ℝ)^(2*k))).mpr
  rw [one_mul,show (2:ℝ)^(2*k)=((2:ℝ)^k)^2 by rw [Nat.mul_comm 2 k,pow_mul]]
  have h1 : (Fintype.card A:ℝ)≤(2:ℝ)^k := by exact_mod_cast hcard
  have h2 : 1≤(2:ℝ)^k := one_le_pow₀ (by norm_num)
  nlinarith

abbrev Kcost (X Y:Type) [Fintype X] [Fintype Y] (k:ℕ) :=
  k*(Fintype.card X+Fintype.card Y)

def permutationLaw (x:X)(y:Y)(a b:A) : ℝ :=
  if b=P.perm x y a then 1/(Fintype.card A:ℝ) else 0

lemma permutationLaw_nonneg (x:X)(y:Y)(a b:A) :
    0≤permutationLaw P x y a b := by
  unfold permutationLaw
  split <;> positivity

lemma permutationLaw_norm (x:X)(y:Y) :
    ∑ a:A,∑ b:A,permutationLaw P x y a b=1 := by
  unfold permutationLaw
  have h (a:A) : (∑ b:A,if b=P.perm x y a then 1/(Fintype.card A:ℝ) else 0)
      =1/(Fintype.card A:ℝ) := by simp
  simp_rw [h]
  simp [Finset.sum_const,nsmul_eq_mul,ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos :
    (0:ℝ)<Fintype.card A)]

lemma successMass_eq_scaled (x:X)(y:Y)(a b:A) :
    successMass P x y a b=pSuccess (A:=A) (k:=k)*permutationLaw P x y a b := by
  rw [successMass_formula]
  unfold pSuccess successProbability permutationLaw
  by_cases h:b=P.perm x y a
  · rw [ite_eq_left h,ite_eq_left h]
    field_simp [ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos :
      (0:ℝ)<Fintype.card A)] <;> ring
  · rw [ite_eq_right h,ite_eq_right h,mul_zero]

/-- Joint law after the common stopping time, obtained by summing the
actual probability of first success after r failed fresh trials. -/
def finalLaw (x:X)(y:Y)(a b:A) : ℝ :=
  ∑' r:ℕ,(1-pSuccess (A:=A) (k:=k))^r*successMass P x y a b

theorem finalLaw_exact (x:X)(y:Y)(a b:A) :
    finalLaw P x y a b=permutationLaw P x y a b := by
  have hp := success_pos (A:=A) (k:=k)
  have hple := success_le_one P
  unfold finalLaw
  rw [tsum_mul_right,tsum_geometric_of_lt_one (sub_nonneg.mpr hple) (by linarith),
      successMass_eq_scaled]
  have hp0 : pSuccess (A:=A) (k:=k)≠0 := ne_of_gt hp
  field_simp [hp0] <;> ring

theorem terminates_almost_surely (P:Data X Y A k) :
    (∑' r:ℕ,(1-pSuccess (A:=A) (k:=k))^r*pSuccess (A:=A) (k:=k))=1 := by
  have hp := success_pos (A:=A) (k:=k)
  have hple := success_le_one P
  rw [tsum_mul_right,tsum_geometric_of_lt_one (sub_nonneg.mpr hple) (by linarith)]
  field_simp [ne_of_gt hp] <;> ring

/-- Mean calls via the elementary tail-sum formula for the positive
integer geometric stopping time: E T=Σ_{r≥0}Pr(T>r). -/
def meanCalls (X Y A:Type) [Fintype X] [Fintype Y] [Fintype A] (k:ℕ) : ℝ :=
  (Kcost X Y k:ℝ)*(∑' r:ℕ,(1-pSuccess (A:=A) (k:=k))^r)

theorem meanCalls_exact (P:Data X Y A k) :
    meanCalls X Y A k =
      (Kcost X Y k:ℝ)*(2:ℝ)^(2*k)/(Fintype.card A:ℝ) := by
  have hp := success_pos (A:=A) (k:=k)
  have hple := success_le_one P
  unfold meanCalls
  rw [tsum_geometric_of_lt_one (sub_nonneg.mpr hple) (by linarith)]
  unfold pSuccess successProbability
  field_simp [ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos :
      (0:ℝ)<Fintype.card A)] <;> ring

theorem meanCalls_poly (P:Data X Y A k) (hbits:2^k<2*Fintype.card A) :
    meanCalls X Y A k≤4*(Fintype.card A:ℝ)*(Kcost X Y k:ℝ) := by
  rw [meanCalls_exact P]
  have h1 : (2:ℝ)^k<2*(Fintype.card A:ℝ) := by exact_mod_cast hbits
  have h2 : (2:ℝ)^(2*k)≤4*(Fintype.card A:ℝ)^2 := by
    rw [show (2:ℝ)^(2*k)=((2:ℝ)^k)^2 by rw [Nat.mul_comm 2 k,pow_mul]]
    nlinarith [show 0≤(2:ℝ)^k by positivity]
  apply (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr
  calc
    (Kcost X Y k:ℝ)*(2:ℝ)^(2*k)
       ≤ (Kcost X Y k:ℝ)*(4*(Fintype.card A:ℝ)^2) :=
         mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- Exact finite-truncation geometric identity, no limit assumption. -/
lemma geometric_prefix (p:ℝ)(R:ℕ) :
    (∑ r ∈ Finset.range R,(1-p)^r*p)=1-(1-p)^R := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ,ih,pow_succ]
    ring

def fallbackLaw (a0 b0 a b:A) : ℝ :=
  if a=a0 ∧ b=b0 then 1 else 0

def finiteLaw (x:X)(y:Y)(a0 b0:A)(R:ℕ)(a b:A) : ℝ :=
  (∑ r ∈ Finset.range R,(1-pSuccess (A:=A) (k:=k))^r*
    successMass P x y a b) +
  (1-pSuccess (A:=A) (k:=k))^R*fallbackLaw a0 b0 a b

theorem finiteLaw_formula (x:X)(y:Y)(a0 b0:A)(R:ℕ)(a b:A) :
    finiteLaw P x y a0 b0 R a b=
      (1-(1-pSuccess (A:=A) (k:=k))^R)*permutationLaw P x y a b+
      (1-pSuccess (A:=A) (k:=k))^R*fallbackLaw a0 b0 a b := by
  unfold finiteLaw
  congr 1
  calc
    _ = ∑ r ∈ Finset.range R,((1-pSuccess (A:=A) (k:=k))^r*
        pSuccess (A:=A) (k:=k))*permutationLaw P x y a b := by
      simp_rw [successMass_eq_scaled,←mul_assoc]
    _ = _ := by rw [←Finset.sum_mul,geometric_prefix]

lemma fallback_norm (a0 b0:A) :
    ∑ a:A,∑ b:A,fallbackLaw a0 b0 a b=1 := by
  have h (a:A) : (∑ b:A,fallbackLaw a0 b0 a b)=
      if a=a0 then (1:ℝ) else 0 := by
    by_cases he:a=a0 <;> simp [fallbackLaw,he]
  simp_rw [h]
  simp

theorem truncation_total_variation (x:X)(y:Y)(a0 b0:A)(R:ℕ) :
    (1/2:ℝ)*(∑ a:A,∑ b:A, |finiteLaw P x y a0 b0 R a b-
      permutationLaw P x y a b|)≤(1-pSuccess (A:=A) (k:=k))^R := by
  let r := (1-pSuccess (A:=A) (k:=k))^R
  have hr : 0≤r := pow_nonneg (sub_nonneg.mpr (success_le_one P)) _
  have hpt (a b:A) :
      |finiteLaw P x y a0 b0 R a b-permutationLaw P x y a b| ≤
        r*(permutationLaw P x y a b+fallbackLaw a0 b0 a b) := by
    rw [finiteLaw_formula]
    change |(1-r)*permutationLaw P x y a b+
        r*fallbackLaw a0 b0 a b-permutationLaw P x y a b|≤_
    rw [show (1-r)*permutationLaw P x y a b+
        r*fallbackLaw a0 b0 a b-permutationLaw P x y a b=
          r*(fallbackLaw a0 b0 a b-permutationLaw P x y a b) by ring,
        abs_mul,abs_of_nonneg hr]
    apply mul_le_mul_of_nonneg_left _ hr
    have h1 := permutationLaw_nonneg P x y a b
    have h2 : 0≤fallbackLaw a0 b0 a b := by unfold fallbackLaw; split <;> positivity
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hs : (∑ a:A,∑ b:A, |finiteLaw P x y a0 b0 R a b-
      permutationLaw P x y a b|)≤
      ∑ a:A,∑ b:A,r*(permutationLaw P x y a b+fallbackLaw a0 b0 a b) := by
    apply Finset.sum_le_sum
    intro a ha
    exact Finset.sum_le_sum (fun b hb=>hpt a b)
  have hsum : (∑ a:A,∑ b:A,r*(permutationLaw P x y a b+
      fallbackLaw a0 b0 a b))=2*r := by
    simp_rw [←Finset.mul_sum,Finset.sum_add_distrib]
    rw [permutationLaw_norm P,fallback_norm]
    ring
  rw [hsum] at hs
  change (1/2:ℝ)*_≤r
  linarith

theorem truncation_exp_bound (P:Data X Y A k) (R:ℕ) :
    (1-pSuccess (A:=A) (k:=k))^R≤
      Real.exp (-(pSuccess (A:=A) (k:=k))*(R:ℝ)) := by
  have hp0 : 0≤1-pSuccess (A:=A) (k:=k) := sub_nonneg.mpr (success_le_one P)
  calc
    _ ≤ (Real.exp (-(pSuccess (A:=A) (k:=k))))^R :=
      pow_le_pow_left₀ hp0 (Real.one_sub_le_exp_neg _) _
    _ = _ := by rw [←Real.exp_nat_mul]; congr 1; ring

end Repetition

#print axioms data_of_perms
#print axioms finalLaw_exact
#print axioms terminates_almost_surely
#print axioms meanCalls_exact
#print axioms meanCalls_poly
#print axioms truncation_total_variation
#print axioms truncation_exp_bound
end ExpectedPR

