module
public import CentroidBase
@[expose] public section
noncomputable section

namespace Erdos1976Centroid
open Polynomial Finset
open scoped BigOperators Classical

@[fun_prop] theorem continuous_poly_eval (p:ℝ[X]) : Continuous (fun t:ℝ => p.eval t) := by
  have h : (fun t:ℝ => p.eval t) = fun t => ∑ i ∈ Finset.range (p.natDegree+1),p.coeff i*t^i := by
    funext t
    exact Polynomial.eval_eq_sum_range t
  rw [h]
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_pow i)

@[fun_prop] theorem continuous_distProd {n : ℕ} (x : Fin n→ℝ) : Continuous (distProd x) := by
  have h : distProd x = (fun t:ℝ => |(rootPoly x).eval t|) := by
    funext t
    exact (abs_eval_rootPoly x t).symm
  rw [h]
  exact (continuous_poly_eval (rootPoly x)).abs

theorem extend_right_of_lt {n : ℕ} {x : Fin n→ℝ} {a b : ℝ}
    (h : Feasible n x a b) (hb : distProd x b < 1) :
    ∃ b' : ℝ, b<b' ∧ Feasible n x a b' := by
  have hopen : IsOpen {t : ℝ | distProd x t < 1} :=
    isOpen_lt (continuous_distProd x) continuous_const
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hopen b hb
  let b' := b+ε/2
  have hb' : b<b' := by dsimp [b']; linarith
  refine ⟨b',hb',⟨h.mean_zero,h.ordered.trans hb'.le,?_,?_⟩⟩
  · intro i; exact ⟨(h.roots i).1,(h.roots i).2.trans hb'.le⟩
  · intro t ht
    by_cases htb : t≤b
    · exact h.bound t ⟨ht.1,htb⟩
    · have hmem : t∈Metric.ball b ε := by
        rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (by linarith)]
        dsimp [b'] at ht; linarith [ht.2]
      exact (hball hmem).le

theorem max_right_level {n : ℕ} {x : Fin n→ℝ} {a b : ℝ}
    (h : Feasible n x a b)
    (hmax : ∀ y c d, Feasible n y c d → d≤b) :
    distProd x b=1 ∧ (rootPoly x).eval b=1 ∧ ∀ i,x i<b := by
  have hb := h.bound b ⟨h.ordered,le_rfl⟩
  have hbd : distProd x b=1 := by
    by_contra hne
    obtain ⟨b',hb',hf⟩ := extend_right_of_lt h (lt_of_le_of_ne hb hne)
    exact (not_lt_of_ge (hmax x a b' hf)) hb'
  have hev : (rootPoly x).eval b=1 := by
    have hh := rootPoly_eval_nonneg_right x b (fun i => (h.roots i).2)
    rw [← abs_of_nonneg hh,abs_eval_rootPoly,hbd]
  refine ⟨hbd,hev,?_⟩
  intro i
  refine lt_of_le_of_ne (h.roots i).2 ?_
  intro hi
  have hz : (rootPoly x).eval b=0 := by rw [←hi,eval_rootPoly_at]
  linarith

theorem extend_left_level {n : ℕ} {x : Fin n→ℝ} {a b : ℝ} (h : Feasible n x a b) :
    ∃ A : ℝ, A≤a ∧ Feasible n x A b ∧ distProd x A=1 ∧
      (rootPoly x).eval A=(-1:ℝ)^n ∧ ∀i,A<x i := by
  have hlo : 1≤distProd x (a-1) := by
    unfold distProd
    calc
      1 = ∏ i : Fin n, (1:ℝ) := by simp
      _ ≤ ∏ i : Fin n, |a-1-x i| := by
        apply Finset.prod_le_prod₀ (fun i _ => zero_le_one)
        intro i _
        rw [abs_of_nonpos (by linarith [(h.roots i).1])]
        linarith [(h.roots i).1]
  have hhi : distProd x a≤1 := h.bound a ⟨le_rfl,h.ordered⟩
  obtain ⟨A,hA,hlev⟩ := intermediate_value_Icc' (show a-1≤a by linarith)
    (continuous_distProd x).continuousOn (show 1∈Set.Icc (distProd x a) (distProd x (a-1)) from ⟨hhi,hlo⟩)
  have hAroots : ∀ i, A≤x i := fun i => hA.2.trans (h.roots i).1
  have hpol := rootPoly_eval_left x A hAroots
  rw [hlev,mul_one] at hpol
  have hstrict : ∀i,A<x i := by
    intro i
    refine lt_of_le_of_ne (hAroots i) ?_
    intro hi
    have hz : (rootPoly x).eval A=0 := by rw [hi,eval_rootPoly_at]
    rw [hpol] at hz
    exact (pow_ne_zero _ (by norm_num : (-1:ℝ)≠0)) hz
  refine ⟨A,hA.2,⟨h.mean_zero,hA.2.trans h.ordered,?_,?_⟩,hlev,hpol,hstrict⟩
  · intro i; exact ⟨hAroots i,(h.roots i).2⟩
  · intro t ht
    by_cases hat : a≤t
    · exact h.bound t ⟨hat,ht.2⟩
    · rw [←hlev]
      unfold distProd
      apply Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
      intro i _
      rw [abs_of_nonpos (by linarith [(h.roots i).1]),abs_of_nonpos (by linarith [hAroots i])]
      linarith [ht.1]

theorem positive_right_of_level {n : ℕ} (hn : 0<n) {x : Fin n→ℝ} {a b : ℝ}
    (h : Feasible n x a b) (hb : ∀i,x i<b) : 0<b := by
  have hsum : ∑ i : Fin n, x i < ∑ i : Fin n, b := by
    apply Finset.sum_lt_sum_of_nonempty (show (Finset.univ : Finset (Fin n)).Nonempty from ⟨⟨0,hn⟩,Finset.mem_univ _⟩)
    intro i _; exact hb i
  rw [h.mean_zero] at hsum
  simp [nsmul_eq_mul] at hsum
  exact pos_of_mul_pos_right hsum (by exact_mod_cast Nat.zero_le n)

end Erdos1976Centroid
