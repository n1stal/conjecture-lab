module
public import UnanimousOdd
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section
namespace UnanimousNS
open scoped BigOperators InnerProductSpace
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false

/-- Cauchy--Schwarz at one pair of even inputs, summed over ALL
outcome labels. This keeps the later constant independent of k. -/
lemma root_product_bound {A:Type*}[Fintype A](d u:A → ℝ)(B E:ℝ)
    (hB:1 ≤ B)(hE:0 ≤ E)(hd:∀ a,0 ≤ d a)(hu:∀ a,0 ≤ u a)
    (hds:∑ a,d a ≤ B*E)(hus:∑ a,(u a)^2 ≤ 1):
    ∑ a,Real.sqrt (d a)*u a ≤ B*Real.sqrt E := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => Real.sqrt (d a)) u
  simp_rw [Real.sq_sqrt (hd _)] at hh
  have hn:0 ≤ ∑ a,Real.sqrt (d a)*u a := Finset.sum_nonneg
    (fun a ha => mul_nonneg (Real.sqrt_nonneg _) (hu a))
  have hD:0 ≤ ∑ a,d a := Finset.sum_nonneg (fun a ha => hd a)
  have hU:0 ≤ ∑ a,u a^2 := Finset.sum_nonneg (fun a ha => sq_nonneg _)
  have hp:(∑ a,d a)*(∑ a,u a^2) ≤ B*E := by
    calc
      _  ≤  (∑ a,d a)*1 := mul_le_mul_of_nonneg_left hus hD
      _  ≤  B*E := by simpa using hds
  have hsq:(∑ a,Real.sqrt (d a)*u a)^2 ≤ (B*Real.sqrt E)^2 := by
    rw [mul_pow,Real.sq_sqrt hE]
    have hB' : B ≤ B^2 := by nlinarith
    exact hh.trans (hp.trans (mul_le_mul_of_nonneg_right hB' hE))
  exact (sq_le_sq₀ hn (mul_nonneg (by linarith) (Real.sqrt_nonneg _))).mp hsq

section Gram
variable {I A H:Type*}[Fintype I][Fintype A][DecidableEq I][DecidableEq A]
  [NormedAddCommGroup H][InnerProductSpace ℝ H]

def energy (v:I → A → H):ℝ := ∑ s,∑ a,‖v s a‖^2

/-- Hilbert/Bessel estimate using actual branch vectors. The per-input
pair bound is uniform over all outcomes and all Hilbert dimensions. -/
theorem gram_sum_bound (psi:H)(hunit:‖psi‖=1)(v:I → A → H)
    (hproj:∀ s a,⟪psi,v s a⟫_ℝ=‖v s a‖^2)
    (horth:∀ s t a b,a≠b → ⟪v s a,v t b⟫_ℝ=0)
    (E:ℝ)(hE:0 ≤ E)
    (hpair:∀ s t,s≠t → (∑ a,|⟪v s a,v t a⟫_ℝ|) ≤ 2*(Fintype.card I:ℝ)*Real.sqrt E):
    energy v ≤ 1+2*(Fintype.card I:ℝ)^3*Real.sqrt E := by
  let W:H := ∑ s:I,∑ a:A,v s a
  let S:ℝ := energy v
  let B:ℝ := (Fintype.card I:ℝ)
  let K:ℝ := 2*B*Real.sqrt E
  have hS:0 ≤ S := Finset.sum_nonneg (fun s hs => Finset.sum_nonneg (fun a ha => sq_nonneg _))
  have hK:0 ≤ K := by unfold K B;positivity
  have hin:⟪psi,W⟫_ℝ=S := by unfold W S energy;rw [inner_sum];simp_rw [inner_sum,hproj]
  have hnorm:S^2 ≤ ‖W‖^2 := by
    have hh := real_inner_le_norm psi W
    rw [hin,hunit,one_mul] at hh
    exact (sq_le_sq₀ hS (norm_nonneg _)).mpr hh
  have hsame(s t:I): (∑ a:A,∑ b:A,⟪v s a,v t b⟫_ℝ)=
      ∑ a:A,⟪v s a,v t a⟫_ℝ := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.sum_eq_single a]
    · intro b hb hba
      exact horth s t a b (Ne.symm hba)
    · simp
  have hsum(s t:I): (∑ a:A,⟪v s a,v t a⟫_ℝ) ≤ 
      (if s=t then ∑ a:A,‖v s a‖^2 else 0)+K := by
    by_cases h:s=t
    · subst t
      simp only [ite_true,real_inner_self_eq_norm_sq]
      linarith
    · rw [ite_eq_right h,zero_add]
      exact (Finset.sum_le_sum (fun a ha => le_abs_self _)).trans (hpair s t h)
  have hn2:‖W‖^2 ≤ S+B^2*K := by
    rw [←real_inner_self_eq_norm_sq]
    unfold W
    simp_rw [sum_inner,inner_sum]
    -- Reorder the middle finite sums to use exact different-label orthogonality.
    have hreord:(∑ s:I,∑ a:A,∑ t:I,∑ b:A,⟪v s a,v t b⟫_ℝ)=
        ∑ s:I,∑ t:I,∑ a:A,∑ b:A,⟪v s a,v t b⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [Finset.sum_comm]
    rw [hreord]
    simp_rw [hsame]
    calc
      _  ≤  ∑ s:I,∑ t:I,((if s=t then ∑ a:A,‖v s a‖^2 else 0)+K)  := 
        Finset.sum_le_sum (fun s hs => Finset.sum_le_sum (fun t ht => hsum s t))
      _ = S+B^2*K := by
        have hd(s:I):(∑ t:I,if s=t then (∑ a:A,‖v s a‖^2) else 0)=
            ∑ a:A,‖v s a‖^2 := by
          rw [Finset.sum_eq_single s]
          · simp
          · intro t ht hne;simp [Ne.symm hne]
          · simp
        simp_rw [Finset.sum_add_distrib,hd,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        unfold S energy B
        ring
  have hsq:S^2 ≤ S+B^2*K := hnorm.trans hn2
  have hC:0 ≤ B^2*K := mul_nonneg (sq_nonneg _) hK
  have hbound:S ≤ 1+B^2*K := by
    by_cases hs:S ≤ 1
    · linarith
    · have h1:1 ≤ S := by linarith
      have h2:S-1 ≤ S*(S-1) := by nlinarith
      nlinarith
  unfold energy at *
  change S ≤ 1+2*B^3*Real.sqrt E
  calc
    S  ≤  1+B^2*K  :=  hbound
    _ = _  := by unfold K;ring
end Gram

def coarseK (m:ℕ):ℝ := 2*(M m)^3

/-- Dimension-independent algebraic consequence of the exact
score/error identity and the Hilbert bound. This deliberately uses
a simpler conservative constant than the sharper paper estimate. -/
theorem positive_gap_from_gram {m:ℕ}(hm:0 < m)(F E S:ℝ)
    (hE:0 ≤ E)(hF:F=ceiling m*(1-E))(hFS:F ≤ S)
    (hS:S ≤ 1+coarseK m*Real.sqrt E):
    F ≤ ceiling m*(1-((ceiling m-1)/(ceiling m+coarseK m))^2)  := by
  have hU := ceiling_pos m
  have hU1 := ceiling_gt_one hm
  have hK:0 ≤ coarseK m := by unfold coarseK;exact mul_nonneg (by norm_num) (pow_nonneg (M_pos m).le _)
  have hUK:0 < ceiling m+coarseK m := add_pos_of_pos_of_nonneg hU hK
  have hR:0 ≤ (ceiling m-1)/(ceiling m+coarseK m) := div_nonneg (by linarith) hUK.le
  have hRlt:(ceiling m-1)/(ceiling m+coarseK m) < 1 := by
    apply (div_lt_iff₀ hUK).mpr
    linarith
  by_cases hF0:F < 0
  · apply le_of_lt (hF0.trans_le ?_)
    apply mul_nonneg hU.le
    nlinarith
  have hEle:E ≤ 1 := by nlinarith [mul_nonneg hU.le (show 0 ≤ F by linarith)]
  have hsqrt:Real.sqrt E ≤ 1 := by
    exact (Real.sqrt_le_one).mpr hEle
  have hsquare:Real.sqrt E^2=E := Real.sq_sqrt hE
  have hEsqrt:E ≤ Real.sqrt E := by nlinarith [Real.sqrt_nonneg E]
  have hmain:ceiling m-1 ≤ (ceiling m+coarseK m)*Real.sqrt E := by
    have he:ceiling m*E ≤ ceiling m*Real.sqrt E := mul_le_mul_of_nonneg_left hEsqrt hU.le
    linarith [hF,hFS,hS]
  have hr:(ceiling m-1)/(ceiling m+coarseK m) ≤ Real.sqrt E := 
    (div_le_iff₀ hUK).mpr (by linarith [hmain])
  have hsq :=  (sq_le_sq₀ hR (Real.sqrt_nonneg E)).mpr hr
  rw [hsquare] at hsq
  rw [hF]
  exact mul_le_mul_of_nonneg_left (by linarith) hU.le

lemma explicit_ceiling_gap {m:ℕ}(hm:0 < m):
    ceiling m*(1-((ceiling m-1)/(ceiling m+coarseK m))^2) < ceiling m := by
  have hU := ceiling_pos m
  have hR:0 < (ceiling m-1)/(ceiling m+coarseK m) := by
    apply div_pos
    · linarith [ceiling_gt_one hm]
    · exact add_pos_of_pos_of_nonneg hU (by unfold coarseK;exact mul_nonneg (by norm_num) (pow_nonneg (M_pos m).le _))
  apply (mul_lt_mul_of_pos_left (show 1-((ceiling m-1)/(ceiling m+coarseK m))^2 < 1 by nlinarith) hU).trans_le
  rw [mul_one]

#print axioms gram_sum_bound
#print axioms positive_gap_from_gram
#print axioms explicit_ceiling_gap
end UnanimousNS
