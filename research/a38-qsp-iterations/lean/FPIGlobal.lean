module
public import FPIDouble

@[expose] public section
open scoped Matrix Topology
open Set
namespace A38FPI
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1000
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section

theorem abs_sub_add (a b:ℝ) : |a-b|≤|a| +|b| := by
  simpa only [sub_eq_add_neg,abs_neg] using abs_add_le a (-b)
theorem abs_one_cos (x:ℝ) : |1+Real.cos x|≤2 := by
  calc
    _ ≤ |(1:ℝ)| +|Real.cos x|:=abs_add_le _ _
    _ ≤ 2:=by have h:=Real.abs_cos_le_one x;norm_num at *;linarith

theorem derivative_bounds (x:S3) :
    |d3E x|≤1 ∧ |d3u x|≤2 ∧ |d3w x|≤2 ∧
      |d2E x|≤2 ∧ |d2u x|≤3 ∧ |d2w x|≤4 := by
  have hsu:=Real.abs_sin_le_one (x 1)
  have hsw:=Real.abs_sin_le_one (x 2)
  have hsa:=Real.abs_sin_le_one (x 0-x 2)
  have hcu:=Real.abs_cos_le_one (x 1)
  have hcw:=Real.abs_cos_le_one (x 2)
  have hca:=Real.abs_cos_le_one (x 0-x 2)
  have hBu:=abs_one_cos (x 1)
  have hBw:=abs_one_cos (x 2)
  have hs2:|Real.sin (x 1)^2|≤1:=by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hsu
  have hA:|Real.cos (x 1)*(1+Real.cos (x 1))-Real.sin (x 1)^2|≤3:=by
    calc
      _ ≤ |Real.cos (x 1)*(1+Real.cos (x 1))| +|Real.sin (x 1)^2|:=abs_sub_add _ _
      _ ≤ 1*2+1:=by rw [abs_mul];gcongr
      _ = _:=by norm_num
  have hB:|Real.sin (x 0-x 2)*(1+Real.cos (x 2))-Real.cos (x 0-x 2)*Real.sin (x 2)|≤3:=by
    calc
      _ ≤ |Real.sin (x 0-x 2)*(1+Real.cos (x 2))| +|Real.cos (x 0-x 2)*Real.sin (x 2)|:=abs_sub_add _ _
      _ ≤ 1*2+1*1:=by simp only [abs_mul];gcongr
      _ = _:=by norm_num
  have hC:|(-Real.sin (x 2))*Real.sin (x 0-x 2)-(1+Real.cos (x 2))*Real.cos (x 0-x 2)|≤3:=by
    calc
      _ ≤ |(-Real.sin (x 2))*Real.sin (x 0-x 2)| +|(1+Real.cos (x 2))*Real.cos (x 0-x 2)|:=abs_sub_add _ _
      _ ≤ 1*1+2*1:=by simp only [abs_mul,abs_neg];gcongr
      _ = _:=by norm_num
  have hD:|Real.cos (x 2)*Real.cos (x 0-x 2)+Real.sin (x 2)*Real.sin (x 0-x 2)|≤2:=by
    calc
      _ ≤ |Real.cos (x 2)*Real.cos (x 0-x 2)| +|Real.sin (x 2)*Real.sin (x 0-x 2)|:=abs_add_le _ _
      _ ≤ 1*1+1*1:=by simp only [abs_mul];gcongr
      _ = _:=by norm_num
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · unfold d3E
    rw [abs_div,abs_of_pos (by norm_num:0<(4:ℝ)),div_le_iff₀ (by norm_num:0<(4:ℝ))]
    simp only [abs_mul,abs_neg]
    calc
      _ ≤ (1:ℝ)*2*1*2:=by gcongr
      _ = _:=by norm_num
  · unfold d3u
    rw [abs_div,abs_of_pos (by norm_num:0<(4:ℝ)),div_le_iff₀ (by norm_num:0<(4:ℝ))]
    simp only [abs_mul]
    calc
      _ ≤ (3:ℝ)*1*2:=by gcongr
      _ ≤ _:=by norm_num
  · unfold d3w
    rw [abs_div,abs_of_pos (by norm_num:0<(4:ℝ)),div_le_iff₀ (by norm_num:0<(4:ℝ))]
    simp only [abs_mul]
    calc
      _ ≤ (1:ℝ)*2*3:=by gcongr
      _ ≤ _:=by norm_num
  · unfold d2E
    rw [abs_div,abs_of_pos (by norm_num:0<(2:ℝ)),div_le_iff₀ (by norm_num:0<(2:ℝ))]
    apply (abs_sub_add _ _).trans
    simp only [abs_mul]
    calc
      _ ≤ (1:ℝ)*2*1+2*1*1:=by gcongr
      _ = _:=by norm_num
  · unfold d2u
    rw [abs_div,abs_of_pos (by norm_num:0<(2:ℝ)),div_le_iff₀ (by norm_num:0<(2:ℝ))]
    apply (abs_sub_add _ _).trans
    simp only [abs_mul,abs_of_pos (by norm_num:0<(2:ℝ))]
    calc
      _ ≤ (2:ℝ)*1*1*2*1+1*1*1:=by gcongr
      _ ≤ _:=by norm_num
  · unfold d2w
    rw [abs_div,abs_of_pos (by norm_num:0<(2:ℝ)),div_le_iff₀ (by norm_num:0<(2:ℝ))]
    apply (abs_add_le _ _).trans
    simp only [abs_mul]
    calc
      _ ≤ (1:ℝ)*3+2*2:=by gcongr
      _ ≤ _:=by norm_num

theorem coord_abs (x:S3) (i:Fin 3) : |x i|≤‖x‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i

theorem row_abs (a b c:ℝ) (v:S3) : |row a b c v|≤(|a| +|b| +|c|)*‖v‖ := by
  rw [row_apply]
  calc
    _ ≤ (|a*v 0| +|b*v 1|)+|c*v 2|:=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (|a| *‖v‖+|b| *‖v‖)+|c| *‖v‖:=by
      simp only [abs_mul]
      exact add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left (coord_abs _ _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (coord_abs _ _) (abs_nonneg _)))
        (mul_le_mul_of_nonneg_left (coord_abs _ _) (abs_nonneg _))
    _ = _:=by ring

theorem baseJac_bound (x:S3) : ‖baseJac x‖≤10 := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩:=derivative_bounds x
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  apply (pi_norm_le_iff_of_nonneg (by positivity:0≤(10:ℝ)*‖v‖)).mpr
  intro i
  fin_cases i
  · change ‖(1-Real.cos (x 0))*v 0‖≤_
    rw [Real.norm_eq_abs,abs_mul]
    have hc:|1-Real.cos (x 0)|≤2:=(abs_sub_add _ _).trans (by norm_num;linarith [Real.abs_cos_le_one (x 0)])
    calc
      _ ≤ 2*‖v‖:=mul_le_mul hc (coord_abs v 0) (abs_nonneg _) (by norm_num)
      _ ≤ _:=by linarith [norm_nonneg v]
  · change ‖v 1-row (d3E x) (d3u x) (d3w x) v‖≤_
    rw [Real.norm_eq_abs]
    have hr:=row_abs (d3E x) (d3u x) (d3w x) v
    have hr':|row (d3E x) (d3u x) (d3w x) v|≤5*‖v‖:=
      hr.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    exact (abs_sub_add _ _).trans (by linarith [coord_abs v 1,hr',norm_nonneg v])
  · change ‖v 2-row (d2E x) (d2u x) (d2w x) v‖≤_
    rw [Real.norm_eq_abs]
    have hr:=row_abs (d2E x) (d2u x) (d2w x) v
    have hr':|row (d2E x) (d2u x) (d2w x) v|≤9*‖v‖:=
      hr.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    exact (abs_sub_add _ _).trans (by linarith [coord_abs v 2,hr'])

theorem step_lipschitz (α:ℝ) (x y:S3) : ‖step α x-step α y‖≤10*‖x-y‖ := by
  rw [step_base,step_base,show baseMap x+desired α-(baseMap y+desired α)=baseMap x-baseMap y by abel]
  exact Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _=>(baseJac_has z).differentiableAt)
    (fun z _=>by rw [(baseJac_has z).fderiv];exact baseJac_bound z)
    (convex_univ : Convex ℝ (Set.univ:Set S3)) (Set.mem_univ y) (Set.mem_univ x)

#print axioms step_lipschitz
end
end A38FPI
