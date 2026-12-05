module
public import RootSumEquality

@[expose] public section
noncomputable section
namespace Erdos1976RootSum
open Real Finset
open scoped BigOperators

/-- Degree one has equality for every root, with no boundary hypothesis. -/
theorem root_boundary_sum_degree_one (a:Fin 1→ℂ) {t:ℝ} (ht:0<t) :
    (∑i,rootLevelDistance a t i)=t := by
  obtain ⟨b,hdis,hlevel⟩ := rootLevelDistance_attained (by decide : 0<1) a ht
  rw [Fin.sum_univ_one,←hdis 0]
  simpa only [Fin.prod_univ_one] using hlevel 0

/-- The sharp universal constant log 2 is approached by actual root
polynomials, in contrast to the strict bound at every finite degree. -/
theorem root_boundary_sum_log_two_sharp (ε:ℝ) (hε:0<ε) :
    ∃n:ℕ,0<n ∧ ∃a:Fin n→ℂ,(∀i,‖a i‖≤1) ∧
      (∑i,rootLevelDistance a 1 i)<log 2+ε := by
  have hL : 0<log 2 := log_pos (by norm_num)
  have hL1 : log 2<1 := by linarith [Real.log_two_lt_d9]
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 ((log 2)^2/ε))
  have hn1 : (1:ℝ)<n := (le_max_left _ _).trans_lt hn
  have hnE : (log 2)^2/ε<(n:ℝ) := (le_max_right _ _).trans_lt hn
  have hn0 : (0:ℝ)<n := by linarith
  have hnpos : 0<n := by exact_mod_cast hn0
  let x := log 2/(n:ℝ)
  have hx : 0<x := div_pos hL hn0
  have hx1 : x≤1 := (div_le_iff₀ hn0).mpr (by linarith)
  have hb := Real.abs_exp_sub_one_sub_id_le (show |x|≤1 by rw [abs_of_nonneg hx.le]; exact hx1)
  have hR := (abs_le.mp hb).2
  have hR' : exp x-1≤x+x^2 := by linarith
  have hnR := mul_le_mul_of_nonneg_left hR' hn0.le
  have hnx : (n:ℝ)*x=log 2 := by dsimp [x]; field_simp [hn0.ne']
  have hnxx : (n:ℝ)*x^2=(log 2)^2/(n:ℝ) := by
    dsimp [x]
    field_simp [hn0.ne'] <;> ring
  rw [mul_add,hnx,hnxx] at hnR
  have hsmall : (log 2)^2/(n:ℝ)<ε := by
    apply (div_lt_iff₀ hn0).mpr
    have hh := (div_lt_iff₀ hε).mp hnE
    simpa [mul_comm] using hh
  obtain ⟨a,ha,_,hS⟩ := root_boundary_sum_attained hnpos (t:=1) (by norm_num)
  refine ⟨n,hnpos,a,ha,?_⟩
  rw [hS,←sharpRadius_eq_rpow n (t:=1) (by norm_num)]
  change (n:ℝ)*(exp (log (1+(1:ℝ))/(n:ℝ))-1)<log 2+ε
  norm_num
  change (n:ℝ)*(exp x-1)<log 2+ε
  linarith

#print axioms root_boundary_sum_lower
#print axioms root_boundary_sum_attained
#print axioms root_boundary_sum_eq_iff
#print axioms root_boundary_sum_degree_one
#print axioms root_boundary_sum_gt_log_two
#print axioms root_boundary_sum_log_two_sharp

end Erdos1976RootSum
