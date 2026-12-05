module
public import IntervalRootsBasic
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

@[expose] public section
noncomputable section
namespace GhRaInterval2026
open Polynomial Finset Real
open scoped BigOperators Classical

theorem intervalQ_degree (n : ℕ) : (intervalQ n).natDegree=n := by
  unfold intervalQ
  rw [natDegree_C_mul (show (2:ℂ)≠0 by norm_num),natDegree_comp,
    Chebyshev.natDegree_T,Int.natAbs_natCast,
    natDegree_C_mul (show (1/2:ℂ)≠0 by norm_num),natDegree_X,mul_one]

theorem intervalQ_monic {n : ℕ} (hn : 0<n) : (intervalQ n).Monic := by
  have hX : (C (1/2:ℂ)*X).natDegree=1 := by
    rw [natDegree_C_mul (show (1/2:ℂ)≠0 by norm_num),natDegree_X]
  unfold intervalQ Monic
  rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp (by rw [hX]; decide),
    Chebyshev.leadingCoeff_T, Chebyshev.natDegree_T, Int.natAbs_natCast,
    leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X,mul_one]
  have h2 : (2:ℂ)*2^(n-1)=2^n := by
    rw [←pow_succ']
    congr 1
    omega
  rw [←mul_assoc,h2,div_pow,one_pow,one_div,mul_inv_cancel₀ (pow_ne_zero _ (by norm_num))]

theorem intervalQ_eval_baseRoot {n : ℕ} (i : Fin n) :
    (intervalQ n).eval (baseRoot i)=0 := by
  have hn : (n:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  have harg : (1/2:ℂ)*baseRoot i= -(Real.cos (angle i):ℂ) := by
    unfold baseRoot offset
    push_cast
    ring
  have hangle : ((n:ℤ):ℝ)*angle i=π/2+(i.val:ℝ)*π := by
    unfold angle
    push_cast
    field_simp [hn] <;> ring
  unfold intervalQ
  rw [eval_mul,eval_C,eval_comp,eval_mul,eval_C,eval_X,harg,
    Chebyshev.T_eval_neg,←Chebyshev.complex_ofReal_eval_T,Chebyshev.T_real_cos,
    hangle,Real.cos_add_nat_mul_pi,Real.cos_pi_div_two,mul_zero]
  simp

theorem intervalQ_eq_rootPolynomial {n : ℕ} (hn : 0<n) :
    intervalQ n = rootPolynomial (@baseRoot n) := by
  have hP : IsMonicOfDegree (intervalQ n) n := ⟨intervalQ_degree n, intervalQ_monic hn⟩
  have hQ : IsMonicOfDegree (rootPolynomial (@baseRoot n)) n :=
    ⟨rootPolynomial_degree _,rootPolynomial_monic _⟩
  have hd : (intervalQ n-rootPolynomial (@baseRoot n)).natDegree < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact hP.natDegree_sub_lt (Nat.ne_of_gt hn) hQ
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ baseRoot_injective _ hd
  intro i
  rw [eval_sub,intervalQ_eval_baseRoot,rootPolynomial_eval]
  have he : (∏ j : Fin n, (baseRoot i-baseRoot j))=0 := by
    apply Finset.prod_eq_zero (mem_univ i)
    exact sub_self _
  rw [he,sub_zero]

private theorem movedIndices_image {n k : ℕ} (hk : k≤n) :
    (movedIndices n k).image Fin.val=range k := by
  ext j
  constructor
  · intro hj
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hj
    exact mem_range.mpr ((mem_filter.mp hi).2)
  · intro hj
    have hjk:=mem_range.mp hj
    refine mem_image.mpr ⟨⟨j,hjk.trans_le hk⟩,?_,rfl⟩
    exact mem_filter.mpr ⟨mem_univ _,hjk⟩

theorem movedIndices_card {n k : ℕ} (hk : k≤n) : (movedIndices n k).card=k := by
  rw [←Finset.card_image_of_injective (movedIndices n k) Fin.val_injective,
    movedIndices_image hk,card_range]

private theorem sum_square_lower (k : ℕ) :
    (k:ℝ)^3/3≤∑ j∈range k, ((j+1:ℕ):ℝ)^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    push_cast at ih ⊢
    have hk : 0≤(k:ℝ) := by positivity
    nlinarith

theorem moved_sum_lower {n k : ℕ} (hk : k≤n) :
    (k:ℝ)^3/(3*(n:ℝ)^2)≤∑ i∈movedIndices n k,offset i := by
  have hs : (∑ i∈movedIndices n k,((i.val+1:ℕ):ℝ)^2)=
      ∑ j∈range k,((j+1:ℕ):ℝ)^2 := by
    rw [←movedIndices_image hk,Finset.sum_image (fun i _ j _ h=>Fin.ext h)]
  calc
    _ = ((k:ℝ)^3/3)/(n:ℝ)^2 := by ring
    _ ≤ (∑ j∈range k,((j+1:ℕ):ℝ)^2)/(n:ℝ)^2 :=
      div_le_div_of_nonneg_right (sum_square_lower k) (sq_nonneg _)
    _ = ∑ i∈movedIndices n k,((i.val+1:ℕ):ℝ)^2/(n:ℝ)^2 := by
      rw [←hs,Finset.sum_div]
    _ ≤ _ := Finset.sum_le_sum fun i _=>offset_lower i

#print axioms intervalQ_eq_rootPolynomial
#print axioms offset_lower
#print axioms offset_upper
#print axioms moved_sum_lower

end GhRaInterval2026
