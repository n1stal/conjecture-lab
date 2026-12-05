module
public import NormingReality
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Order.Interval.Set.Infinite

@[expose] public section
noncomputable section
namespace ErdosDiscreteNorm
open Polynomial Finset Set
open scoped BigOperators

/-- Any strict witness of degree at most D can be perturbed and normalized
to exact degree D without losing the strict inequality. -/
theorem exact_degree_strict_witness {N D : ℕ} (nodes : Fin N → ℝ)
    (hmem : ∀ i, nodes i ∈ Set.Icc (-1) 1)
    {A x : ℝ} (hA : 0 ≤ A) (hx : x ∈ Set.Icc (-1) 1)
    (P : Polynomial ℝ) (hP : P.natDegree ≤ D)
    (hs : ∀ i, |P.eval (nodes i)| ≤ 1) (ht : A < |P.eval x|) :
    ∃ Q : Polynomial ℝ, Q.degree = (D:WithBot ℕ) ∧
      (∀ i, |Q.eval (nodes i)| ≤ 1) ∧ A < |Q.eval x| := by
  have hP0 : P ≠ 0 := by
    intro h
    simp [h] at ht
    linarith
  rcases eq_or_lt_of_le hP with he | hlt
  · refine ⟨P,?_,hs,ht⟩
    rw [Polynomial.degree_eq_natDegree hP0,he]
  · let δ : ℝ := (|P.eval x|-A)/(2*(A+1))
    have hAp : 0 < A+1 := by linarith
    have hδ : 0 < δ := div_pos (sub_pos.mpr ht) (by positivity)
    have hδ1 : 0 < 1+δ := by linarith
    let B := P + Polynomial.C δ * Polynomial.X^D
    let Q := Polynomial.C ((1+δ)⁻¹) * B
    have hdB : B.natDegree = D := by
      dsimp only [B]
      have hdX : (Polynomial.C δ * Polynomial.X^D).natDegree = D :=
        Polynomial.natDegree_C_mul_X_pow D δ hδ.ne'
      rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (by rw [hdX]; exact hlt),hdX]
    have hdQ : Q.natDegree = D := by
      dsimp only [Q]
      rw [Polynomial.natDegree_C_mul (inv_ne_zero hδ1.ne'),hdB]
    have hQ0 : Q ≠ 0 := by
      intro h
      rw [h,Polynomial.natDegree_zero] at hdQ
      omega
    have hval (y : ℝ) : Q.eval y = (P.eval y+δ*y^D)/(1+δ) := by
      simp only [Q,B,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_add,
        Polynomial.eval_pow,Polynomial.eval_X,div_eq_inv_mul]
    have hcost (y : ℝ) (hy : y ∈ Set.Icc (-1) 1) : |δ*y^D| ≤ δ := by
      rw [abs_mul,abs_of_pos hδ,abs_pow]
      have hy1 : |y| ≤ 1 := abs_le.mpr hy
      exact mul_le_of_le_one_right hδ.le (pow_le_one₀ (abs_nonneg _) hy1)
    refine ⟨Q,by rw [Polynomial.degree_eq_natDegree hQ0,hdQ],?_,?_⟩
    · intro i
      rw [hval,abs_div,abs_of_pos hδ1]
      apply (div_le_one₀ hδ1).2
      exact (abs_add_le _ _).trans (add_le_add (hs i) (hcost _ (hmem i)))
    · have htri : |P.eval x| ≤ |P.eval x+δ*x^D|+|δ*x^D| := calc
        _ = |(P.eval x+δ*x^D)-δ*x^D| := by rw [add_sub_cancel_right]
        _ ≤ _ := abs_sub _ _
      have hδcal : δ*(A+1) = (|P.eval x|-A)/2 := by
        dsimp [δ]
        field_simp [hAp.ne']
      have hgt : A*(1+δ) < |P.eval x+δ*x^D| := by
        nlinarith [hcost _ hx]
      rw [hval,abs_div,abs_of_pos hδ1]
      exact (lt_div_iff₀ hδ1).2 hgt

/-- The undersampled case is exactly soluble by a genuine monic product,
possibly with repeated nodes. There is no implicit distinctness assumption. -/
theorem undersampled_exact_degree {N D : ℕ} (hND : N ≤ D)
    (nodes : Fin N → ℝ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ P : Polynomial ℝ, P.degree = (D:WithBot ℕ) ∧
      (∀ i, P.eval (nodes i) = 0) ∧
      ∃ x ∈ Set.Icc (-1:ℝ) 1, A < |P.eval x| := by
  classical
  let B : Polynomial ℝ := ∏ i : Fin N, (Polynomial.X - Polynomial.C (nodes i))
  let Q : Polynomial ℝ := Polynomial.X^(D-N)*B
  have hB : B.Monic := by
    dsimp only [B]
    exact Polynomial.monic_prod_X_sub_C nodes Finset.univ
  have hQ : Q.Monic := (Polynomial.monic_X.pow _).mul hB
  have hdB : B.natDegree = N := by
    dsimp only [B]
    rw [Polynomial.natDegree_prod_of_monic (Finset.univ : Finset (Fin N))
      (fun i => Polynomial.X - Polynomial.C (nodes i))
      (fun i _ => Polynomial.monic_X_sub_C (nodes i))]
    simp
  have hdQ : Q.natDegree = D := by
    dsimp only [Q]
    rw [Polynomial.natDegree_mul (Polynomial.monic_X.pow _).ne_zero hB.ne_zero,
      Polynomial.natDegree_X_pow,hdB]
    omega
  have hs (i : Fin N) : Q.eval (nodes i) = 0 := by
    dsimp only [Q,B]
    rw [Polynomial.eval_mul,Polynomial.eval_prod]
    have hz : (∏ j : Fin N, (Polynomial.X-Polynomial.C (nodes j)).eval (nodes i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [hz,mul_zero]
  obtain ⟨x,hx,hnot⟩ := (Set.Icc_infinite (by norm_num : (-1:ℝ)<1)).exists_notMem_finite
    (Polynomial.finite_setOfPred_isRoot hQ.ne_zero)
  change ¬ Q.eval x = 0 at hnot
  have hxp : 0 < |Q.eval x| := abs_pos.mpr hnot
  let c : ℝ := (A+1)/|Q.eval x|
  have hc : 0 < c := div_pos (by linarith) hxp
  let P := Polynomial.C c*Q
  refine ⟨P,?_,?_,x,hx,?_⟩
  · dsimp only [P]
    rw [Polynomial.degree_C_mul hc.ne',Polynomial.degree_eq_natDegree hQ.ne_zero,hdQ]
  · intro i
    simp [P,hs i]
  · dsimp only [P]
    rw [Polynomial.eval_mul,Polynomial.eval_C,abs_mul,abs_of_pos hc]
    have hce : c*|Q.eval x| = A+1 := by
      dsimp [c]
      exact div_mul_cancel₀ _ hxp.ne'
    rw [hce]
    linarith

end ErdosDiscreteNorm
