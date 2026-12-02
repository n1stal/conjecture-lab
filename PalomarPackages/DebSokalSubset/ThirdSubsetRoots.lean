module
public import ThirdSubsetAlgebra
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Multiset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
@[expose] public section
namespace ThirdSubset
open Polynomial Finset

noncomputable def row (n : ℕ) : ℝ[X] :=
  ∑ k ∈ range (n+1), monomial k (S n k : ℝ)

private theorem coeff_row (n k : ℕ) :
    (row n).coeff k = if k ≤ n then (S n k : ℝ) else 0 := by
  by_cases h : k ≤ n
  · simp [row, Polynomial.coeff_monomial, Finsupp.single_apply, h, Nat.lt_succ_of_le h]
  · have hk : ¬ k < n+1 := by omega
    simp [row, Polynomial.coeff_monomial, Finsupp.single_apply, h, hk]

private theorem row_degree (n : ℕ) : (row n).natDegree = n := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_row, ite_eq_right (by omega)]
  · rw [coeff_row, ite_eq_left le_rfl]
    exact_mod_cast Nat.ne_of_gt (top_pos n)

private theorem row_leading (n : ℕ) : (row n).leadingCoeff = (S n n:ℝ) := by
  rw [Polynomial.leadingCoeff, row_degree, coeff_row, ite_eq_left le_rfl]

private theorem root_nonpositive (n : ℕ) (x : ℝ) (hx : x ∈ (row n).roots) : x ≤ 0 := by
  by_contra! h
  have heval := (Polynomial.mem_roots'.mp hx).2
  have hpos : 0 < (row n).eval x := by
    unfold row
    change 0 < (Polynomial.evalRingHom x) (∑ k ∈ range (n+1), monomial k (S n k : ℝ))
    rw [map_sum]
    change 0 < ∑ k ∈ range (n+1), (monomial k (S n k : ℝ)).eval x
    simp only [Polynomial.eval_monomial]
    apply Finset.sum_pos'
    · intro k hk
      positivity
    · refine ⟨n, Finset.mem_range.mpr (by omega), ?_⟩
      have ha : 0 < (S n n:ℝ) := by exact_mod_cast top_pos n
      positivity
  exact (ne_of_gt hpos) heval

private noncomputable def revProd (l : Multiset ℝ) : ℝ[X] :=
  (l.map fun a => 1 + C (-a) * X).prod

private theorem reverse_prod (l : Multiset ℝ) :
    (l.map (X - C ·)).prod.reverse = revProd l := by
  have h1 : (1:ℝ[X]).reverse = 1 := by simpa using Polynomial.reverse_C (1:ℝ)
  have hX : (X:ℝ[X]).reverse = 1 := by simpa [h1] using Polynomial.reverse_mul_X (1:ℝ[X])
  induction l using Multiset.induction_on with
  | empty => simpa [revProd] using h1
  | cons a l ih =>
    have hlin : (X - C a).reverse = 1 + C (-a)*X := by
      rw [sub_eq_add_neg, ← C_neg, Polynomial.reverse_add_C, Polynomial.natDegree_X, pow_one, hX]
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.reverse_mul_of_domain, ih, hlin]
    simp only [revProd, Multiset.map_cons, Multiset.prod_cons]

private theorem coeff1mul (a : ℝ) (g : ℝ[X]) :
    ((1+C a*X)*g).coeff 1 = g.coeff 1 + a*g.coeff 0 := by
  rw [add_mul, one_mul, Polynomial.coeff_add]
  rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]

private theorem coeff2mul (a : ℝ) (g : ℝ[X]) :
    ((1+C a*X)*g).coeff 2 = g.coeff 2 + a*g.coeff 1 := by
  rw [add_mul, one_mul, Polynomial.coeff_add]
  rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]

private theorem coeff3mul (a : ℝ) (g : ℝ[X]) :
    ((1+C a*X)*g).coeff 3 = g.coeff 3 + a*g.coeff 2 := by
  rw [add_mul, one_mul, Polynomial.coeff_add]
  rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]

private theorem revCoeffs (l : Multiset ℝ) :
    let g := revProd l
    g.coeff 0 = 1 ∧
    g.coeff 1 = (l.map fun a => -a).sum ∧
    g.coeff 1 ^ 2 - 2*g.coeff 2 = (l.map fun a => (-a)^2).sum ∧
    g.coeff 1 ^ 3 - 3*g.coeff 1*g.coeff 2 + 3*g.coeff 3 =
      (l.map fun a => (-a)^3).sum := by
  induction l using Multiset.induction_on with
  | empty =>
    have h : revProd (0:Multiset ℝ) = C 1 := by simp [revProd]
    rw [h]
    norm_num only [Polynomial.coeff_C, Multiset.map_zero, Multiset.sum_zero, ite_eq_left rfl]
    norm_num
  | cons a l ih =>
    dsimp at ih ⊢
    obtain ⟨h0,h1,h2,h3⟩ := ih
    have h : revProd (a ::ₘ l) = (1+C (-a)*X)*revProd l := by simp [revProd]
    rw [h]
    simp only [Polynomial.mul_coeff_zero, Polynomial.coeff_add, AddMonoidAlgebra.coeff_one_zero,
       Polynomial.coeff_X_zero, mul_zero, add_zero, one_mul, h0,
      coeff1mul, coeff2mul, coeff3mul, Multiset.map_cons, Multiset.sum_cons]
    constructor
    · trivial
    constructor
    · rw [h1]; ring
    constructor
    · rw [← h2]
      ring
    · rw [← h3]
      ring

private theorem moment_cs (l : Multiset ℝ) (h : ∀ a ∈ l, a ≤ 0) :
    ((l.map fun a => (-a)^2).sum)^2 ≤
      (l.map fun a => -a).sum * (l.map fun a => (-a)^3).sum := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons a l ih =>
    have ha : a ≤ 0 := h a (Multiset.mem_cons_self _ _)
    have hl : ∀ b ∈ l, b ≤ 0 := fun b hb => h b (Multiset.mem_cons_of_mem hb)
    have ih' := ih hl
    have hs : 0 ≤ (l.map fun b => (-b)*(-b+a)^2).sum := by
      apply Multiset.sum_nonneg
      intro z hz
      obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hz
      exact mul_nonneg (neg_nonneg.mpr (hl b hb)) (sq_nonneg _)
    have eq : (l.map fun b => (-b)*(-b+a)^2).sum =
        (l.map fun b => (-b)^3).sum + 2*a*(l.map fun b => (-b)^2).sum +
          a^2*(l.map fun b => -b).sum := by
      -- multiset sum linearity
      calc
        _ = (l.map fun b => (-b)^3 + 2*a*(-b)^2 + a^2*(-b)).sum := by
          congr 1
          apply Multiset.map_congr rfl
          intro b hb
          ring
        _ = _ := by
          simp [Multiset.sum_map_add, Multiset.sum_map_mul_left, Multiset.sum_map_neg']
          simpa [id] using (Multiset.sum_map_mul_left (s:=l) (a:=a^2) (f:=id))
    rw [eq] at hs
    have hra : 0 ≤ -a := neg_nonneg.mpr ha
    have hm : 0 ≤ (-a) * ((l.map fun b => (-b)^3).sum + 2*a*(l.map fun b => (-b)^2).sum +
          a^2*(l.map fun b => -b).sum) := mul_nonneg hra hs
    simp only [Multiset.map_cons, Multiset.sum_cons]
    nlinarith

private theorem rev_row_coeff (n j : ℕ) (hj : j ≤ n) :
    (row n).reverse.coeff j = (S n (n-j):ℝ) := by
  rw [Polynomial.coeff_reverse, row_degree, Polynomial.revAt_le hj, coeff_row, ite_eq_left (by omega)]

theorem subset_nonreal (n : ℕ) (hn : 4 ≤ n) : ¬ (row n).Splits := by
  intro hs
  let l := (row n).roots
  have hf := hs.eq_prod_roots
  have hr : (row n).reverse = C (S n n : ℝ) * revProd l := by
    conv_lhs => rw [hf]
    rw [Polynomial.reverse_mul_of_domain, Polynomial.reverse_C, reverse_prod, row_leading]
  have he (j : ℕ) (hj : j ≤ n) : (revProd l).coeff j = E n j := by
    have h := rev_row_coeff n j hj
    rw [hr, Polynomial.coeff_C_mul] at h
    unfold E
    apply (eq_div_iff (by exact_mod_cast Nat.ne_of_gt (top_pos n))).2
    simpa [mul_comm] using h
  have h1 := he 1 (by omega)
  have h2 := he 2 (by omega)
  have h3 := he 3 (by omega)
  obtain ⟨_,c1,c2,c3⟩ := revCoeffs l
  have hp := moment_cs l (fun a ha => root_nonpositive n a ha)
  rw [← c1, ← c2, ← c3, h1,h2,h3] at hp
  have hnonneg : 0 ≤ newtonDet (E n 1) (E n 2) (E n 3) := by
    unfold newtonDet
    linarith
  exact (not_lt_of_ge hnonneg) (newton_negative n hn)

#print axioms subset_nonreal
end ThirdSubset
