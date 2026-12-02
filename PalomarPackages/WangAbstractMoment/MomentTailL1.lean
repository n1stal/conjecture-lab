module
public import MomentTail
public import MomentL1

@[expose] public section
open MeasureTheory Polynomial Finset
open scoped BigOperators
namespace WangMomentSharp
variable {I : Type*} [Fintype I]

noncomputable def polyTail (v:I→ℝ) (p:ℝ[X]) (t:ℝ) : ℝ :=
  p.eval (t^2) * (t^2 * signedTail v t)

theorem polyTail_expand (v:I→ℝ) (p:ℝ[X]) (k:ℕ) (hp:p.natDegree<k) :
    polyTail v p = fun t=> ∑ i ∈ range k,
      p.coeff i*(t^(2*(i+1))*signedTail v t) := by
  funext t
  unfold polyTail
  rw [Polynomial.eval_eq_sum_range' hp, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [pow_mul, pow_succ]
  ring

theorem polyTail_integrable (v:I→ℝ) (p:ℝ[X]) :
    Integrable (polyTail v p) volume := by
  rw [polyTail_expand v p (p.natDegree+1) (Nat.lt_succ_self _)]
  apply integrable_finsetSum
  intro i hi
  exact (tail_integrable v (i+1)).const_mul _

theorem polyTail_integral_zero (v:I→ℝ) (p:ℝ[X]) (k:ℕ) (hp:p.natDegree<k)
    (hm:∀ j,1≤j→j≤k→∑ i,(v i)^(2*j+1)=0) :
    (∫ t,polyTail v p t)=0 := by
  rw [polyTail_expand v p k hp, integral_finsetSum]
  · simp only [integral_const_mul]
    apply Finset.sum_eq_zero
    intro i hi
    rw [tail_integral_exact, hm (i+1) (by omega) (by exact Nat.succ_le_of_lt (mem_range.mp hi)), zero_div, mul_zero]
  · intro i hi
    exact (tail_integrable v (i+1)).const_mul _

/-- Exact weighted L1 extremality for the actual signed tail of a finite
real list, conditional only on the original vanishing moments and alignment
of residual root signs with the signed tail. No abstract moment integral
is assumed. -/
theorem signedTail_l1_min (v:I→ℝ) (k:ℕ) (hk:0<k) (p q:ℝ[X])
    (hp:p.Monic) (hq:q.Monic) (hpd:p.natDegree=k) (hqd:q.natDegree=k)
    (hm:∀ j,1≤j→j≤k→∑ i,(v i)^(2*j+1)=0)
    (hsign:∀ᵐ t ∂volume, 0≤polyTail v p t) :
    (∫ t, t^2 * |signedTail v t| * |p.eval (t^2)|) ≤
      ∫ t,t^2 * |signedTail v t| * |q.eval (t^2)| := by
  have hPQ : (q-p).natDegree < k := by
    by_cases h : q-p = 0
    · simpa [h] using hk
    · apply (Polynomial.natDegree_lt_iff_degree_lt h).2
      have hd : q.degree = p.degree := by
        rw [Polynomial.degree_eq_natDegree hq.ne_zero, Polynomial.degree_eq_natDegree hp.ne_zero, hqd, hpd]
      have hlt := Polynomial.degree_sub_lt_left hd hq.ne_zero (hq.trans hp.symm)
      rw [Polynomial.degree_eq_natDegree hq.ne_zero, hqd] at hlt
      exact hlt
  have hzero := polyTail_integral_zero v (q-p) k hPQ hm
  have hfun : polyTail v (q-p) = polyTail v q - polyTail v p := by
    funext t
    simp only [polyTail, Polynomial.eval_sub, Pi.sub_apply]
    ring
  have hpint := polyTail_integrable v p
  have hqint := polyTail_integrable v q
  rw [hfun, integral_sub' hqint hpint] at hzero
  have ap (r:ℝ[X]): (fun t => t^2 * |signedTail v t| * |r.eval (t^2)|) =
      fun t => |polyTail v r t| := by
    funext t
    rw [polyTail, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t)]
    ring
  rw [ap p,ap q]
  have hpeq : (∫ t,|polyTail v p t|)=(∫ t,polyTail v p t) :=
    integral_congr_ae (hsign.mono fun t ht=>abs_of_nonneg ht)
  have hqle : (∫ t,polyTail v q t)≤∫ t,|polyTail v q t| :=
    integral_mono hqint hqint.abs fun t=>le_abs_self _
  rw [hpeq]
  linarith

#print axioms signedTail_l1_min
end WangMomentSharp
