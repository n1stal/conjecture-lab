module
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section
namespace SSGraphIntersections
open Finset
open scoped Classical

private def gdot {α : Type} [Fintype α] (x y : α → ℝ) : ℝ := ∑ a, x a*y a

private lemma sq_dot_sum {ι α : Type} [Fintype ι] [Fintype α] (u : ι → α → ℝ) :
    (∑ i, ∑ j, gdot (u i) (u j)) = ∑ a, (∑ i, u i a)^2 := by
  classical
  simp only [gdot, pow_two, Fintype.sum_mul_sum]
  calc
    (∑ i, ∑ j, ∑ a, u i a*u j a) = ∑ i, ∑ a, ∑ j, u i a*u j a := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
    _ = _ := by rw [Finset.sum_comm]

private lemma sum_permute {ι α : Type} [Fintype ι] [Fintype α]
    (f : ι → ι → α → α → ℝ) :
    (∑ i, ∑ j, ∑ a, ∑ b, f i j a b) = ∑ a, ∑ b, ∑ i, ∑ j, f i j a b := by
  classical
  calc
    _ = ∑ i, ∑ a, ∑ b, ∑ j, f i j a b := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]

private lemma gram_swap {ι α : Type} [Fintype ι] [Fintype α] (u : ι → α → ℝ) :
    (∑ i, ∑ j, gdot (u i) (u j)^2) =
    ∑ a, ∑ b, gdot (fun i => u i a) (fun i => u i b)^2 := by
  classical
  simp only [gdot, pow_two, Fintype.sum_mul_sum]
  rw [sum_permute (fun i j a b => (u i a*u j a)*(u i b*u j b))]
  apply Finset.sum_congr rfl; intro a ha
  apply Finset.sum_congr rfl; intro b hb
  apply Finset.sum_congr rfl; intro i hi
  apply Finset.sum_congr rfl; intro j hj
  ring

private lemma normalized_bound {ι α : Type} [Fintype ι] [Fintype α] (u : ι → α → ℝ)
    (hunit : ∀ i, ∑ a, (u i a)^2 = 1)
    (hneg : ∀ i j, i≠j → gdot (u i) (u j)≤0) :
    Fintype.card ι ≤ 2*Fintype.card α := by
  classical
  let A : α → α → ℝ := fun a b => gdot (fun i => u i a) (fun i => u i b)
  have htotal : 0 ≤ ∑ i, ∑ j, gdot (u i) (u j) := by
    rw [sq_dot_sum]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hpoint (i j : ι) : (gdot (u i) (u j))^2 + gdot (u i) (u j) ≤
      (if i=j then (2:ℝ) else 0) := by
    by_cases h:i=j
    · subst j
      have hself : gdot (u i) (u i)=1 := by simpa [gdot,pow_two] using hunit i
      norm_num [hself]
    · rw [if_neg h]
      have hout := hneg i j h
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ (u i) (u j)
      rw [hunit i,hunit j, one_mul] at hcs
      change (gdot (u i) (u j))^2 ≤ 1 at hcs
      have hone : -1 ≤ gdot (u i) (u j) := by
        by_contra! hbad
        nlinarith [mul_pos_of_neg_of_neg (show gdot (u i) (u j)+1<0 by linarith)
          (show gdot (u i) (u j)-1<0 by linarith)]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hout (show 0≤gdot (u i) (u j)+1 by linarith)]
  have hs := Finset.sum_le_sum (s:=@univ ι _)
    (fun i _ => Finset.sum_le_sum (s:=@univ ι _) (fun j _ => hpoint i j))
  simp only [Finset.sum_add_distrib] at hs
  have hc : (∑ i:ι, ∑ j:ι, (if i=j then (2:ℝ) else 0)) = (Fintype.card ι:ℝ)*2 := by
    simp
  rw [hc] at hs
  have hgr : (∑ a, ∑ b, A a b ^2) ≤ (Fintype.card ι:ℝ)*2 := by
    change (∑ a, ∑ b, gdot (fun i => u i a) (fun i => u i b)^2) ≤ _
    rw [←gram_swap]
    linarith
  have htrace : (∑ a, A a a) = (Fintype.card ι:ℝ) := by
    change (∑ a, ∑ i, u i a*u i a) = _
    rw [Finset.sum_comm]
    simp_rw [←sq,hunit]
    simp
  have hdiag : (∑ a, A a a ^2) ≤ (∑ a, ∑ b, A a b ^2) := by
    apply Finset.sum_le_sum
    intro a ha
    exact Finset.single_le_sum (fun b _ => sq_nonneg (A a b)) (Finset.mem_univ a)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (@univ α _) (fun _ => (1:ℝ)) (fun a => A a a)
  simp only [one_mul, one_pow, Finset.sum_const, card_univ, nsmul_eq_mul, mul_one] at hcs
  rw [htrace] at hcs
  have hdim : 0 ≤ (Fintype.card α:ℝ) := Nat.cast_nonneg _
  have hineq := hcs.trans (mul_le_mul_of_nonneg_left (hdiag.trans hgr) hdim)
  by_contra! hbad
  have hb : 2*(Fintype.card α:ℝ) < (Fintype.card ι:ℝ) := by exact_mod_cast hbad
  have hpos : 0 < (Fintype.card ι:ℝ) := by linarith
  nlinarith [mul_pos hpos (show 0<(Fintype.card ι:ℝ)-2*(Fintype.card α:ℝ) by linarith)]

/-- Rankin's orthoplex bound in real coordinate form: a collection of
nonzero vectors with pairwise nonpositive inner products has at most twice
the ambient dimension. The proof uses two rearrangements of finite sums
and Cauchy-Schwarz; no distinctness of coordinate supports is assumed. -/
theorem nonpositive_vectors_bound {ι α : Type} [Fintype ι] [Fintype α]
    (x : ι → α → ℝ) (hne : ∀ i, ∃ a, x i a ≠ 0)
    (hdot : ∀ i j, i≠j → ∑ a, x i a*x j a ≤ 0) :
    Fintype.card ι ≤ 2*Fintype.card α := by
  classical
  let S : ι → ℝ := fun i => ∑ a, (x i a)^2
  let R : ι → ℝ := fun i => Real.sqrt (S i)
  have hS (i : ι) : 0 < S i := by
    obtain ⟨a,ha⟩ := hne i
    exact lt_of_lt_of_le (sq_pos_of_ne_zero ha)
      (Finset.single_le_sum (s:=univ) (fun b _ => sq_nonneg (x i b)) (Finset.mem_univ a))
  have hR (i : ι) : 0<R i := Real.sqrt_pos.2 (hS i)
  have hRR (i : ι) : R i^2=S i := Real.sq_sqrt (hS i).le
  apply normalized_bound (fun i a => x i a/R i)
  · intro i
    simp_rw [div_pow]
    rw [←Finset.sum_div, hRR]
    exact div_self (ne_of_gt (hS i))
  · intro i j hij
    change (∑ a, (x i a/R i)*(x j a/R j))≤0
    simp_rw [div_mul_div_comm]
    rw [←Finset.sum_div]
    exact div_nonpos_of_nonpos_of_nonneg (hdot i j hij) (mul_pos (hR i) (hR j)).le

end SSGraphIntersections
