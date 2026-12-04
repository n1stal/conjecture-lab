module
public import NLFTWienerCoeff
public import NLFTLp2

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators ENNReal
open UniformSpace Filter
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

def finiteL2L:Laurent→L[ℂ]FourierL2 :=
  LinearMap.mkContinuous
    {toFun:=l2Emb
     map_add':=l2Emb_add
     map_smul':=by
       intro c p
       apply lp.ext
       funext k
       change coef (c • p) k=c*coef p k
       exact coef_smul c p k}
    1 (by
      intro p
      change ‖l2Emb p‖≤1*‖p‖
      rw [one_mul,norm_laurent]
      exact l2Emb_norm_le_Wnorm p)

@[simp] lemma finiteL2L_apply (p:Laurent):finiteL2L p=l2Emb p:=rfl

/-- Canonical actual coefficient embedding of Wiener data into
square-summable Fourier data. -/
def wToL2:Wiener→L[ℂ]FourierL2:=finiteL2L.fromCompletion

@[simp] lemma wToL2_emb (p:Laurent):wToL2 (wEmb p)=l2Emb p := by
  change finiteL2L.fromCompletion (p:Wiener)=l2Emb p
  rw [ContinuousLinearMap.fromCompletion_apply_coe,finiteL2L_apply]

@[simp] lemma wToL2_apply (x:Wiener)(k:ℤ):wToL2 x k=wcoef x k := by
  refine UniformSpace.Completion.induction_on x ?_ ?_
  · exact isClosed_eq ((lp.evalCLM ℂ (fun _ : ℤ=>ℂ) (2:ℝ≥0∞) k).continuous.comp wToL2.continuous)
      (wcoef_cont k)
  · intro p
    change wToL2 (wEmb p) k=wcoef (wEmb p) k
    rw [wToL2_emb,wcoef_emb,l2Emb_apply]

def norm2W (x:Wiener):ℝ:=‖wToL2 x‖

@[fun_prop] lemma norm2W_cont:Continuous norm2W:=continuous_norm.comp wToL2.continuous
lemma norm2W_nonneg (x:Wiener):0≤norm2W x:=norm_nonneg _
@[simp] lemma norm2W_zero:norm2W 0=0:=by simp [norm2W]
@[simp] lemma norm2W_emb (p:Laurent):norm2W (wEmb p)=‖l2Emb p‖:=by rw [norm2W,wToL2_emb]
@[simp] lemma norm2W_neg (x:Wiener):norm2W (-x)=norm2W x:=by simp [norm2W]
lemma norm2W_add (x y:Wiener):norm2W (x+y)≤norm2W x+norm2W y:=by
  unfold norm2W
  rw [map_add]
  exact norm_add_le _ _
lemma norm2W_sub (x y:Wiener):norm2W (x-y)≤norm2W x+norm2W y:=by
  unfold norm2W
  rw [map_sub]
  exact norm_sub_le _ _
lemma norm2W_from_diff (x y:Wiener):norm2W x≤norm2W (x-y)+norm2W y:=by
  have h:=norm2W_add (x-y) y
  rwa [sub_add_cancel] at h
lemma norm2W_smul (c:ℂ)(x:Wiener):norm2W (c • x)=‖c‖*norm2W x:=by
  unfold norm2W
  rw [map_smul,norm_smul]
lemma norm2W_scalar (c:ℂ)(x:Wiener):norm2W (wscalar c*x)=‖c‖*norm2W x:=by
  rw [←wscalar_smul,norm2W_smul]

lemma norm2W_le_norm (x:Wiener):norm2W x≤‖x‖ := by
  refine UniformSpace.Completion.induction_on x ?_ ?_
  · exact isClosed_le norm2W_cont continuous_norm
  · intro p
    change norm2W (wEmb p)≤‖wEmb p‖
    rw [norm2W_emb,norm_wEmb]
    exact l2Emb_norm_le_Wnorm p

lemma norm2W_coeff (x:Wiener)(k:ℤ):‖wcoef x k‖≤norm2W x := by
  have h:=l2_coordinate_le (wToL2 x) k
  rw [wToL2_apply] at h
  exact h

lemma norm2W_sq (x:Wiener):norm2W x^2=∑' k:ℤ,‖wcoef x k‖^2 := by
  unfold norm2W
  rw [l2_norm_sq]
  simp_rw [wToL2_apply]

lemma norm2W_project (P:ℤ→Prop)(x:Wiener):norm2W (wproject P x)≤norm2W x := by
  unfold norm2W
  apply lp.norm_mono (by norm_num : (2:ℝ≥0∞)≠0)
  intro k
  rw [wToL2_apply,wToL2_apply,wcoef_project]
  classical
  by_cases h:P k <;> simp [h]

@[simp] lemma norm2W_reflect (x:Wiener):norm2W (wreflect x)=norm2W x := by
  apply (sq_eq_sq₀ (norm2W_nonneg _) (norm2W_nonneg _)).mp
  rw [norm2W_sq,norm2W_sq]
  simp_rw [wcoef_reflect,norm_star]
  exact (Equiv.neg ℤ).tsum_eq (fun k=>‖wcoef x k‖^2)

lemma norm2W_mono_mul (c:ℂ)(k:ℤ)(x:Wiener):
    norm2W (wmono k c*x)=‖c‖*norm2W x := by
  apply (sq_eq_sq₀ (norm2W_nonneg _) (mul_nonneg (norm_nonneg _) (norm2W_nonneg _))).mp
  rw [norm2W_sq,mul_pow,norm2W_sq]
  simp_rw [wcoef_mono_mul,norm_mul,mul_pow]
  rw [tsum_mul_left]
  have h: (∑' j:ℤ,‖wcoef x (j+(-k))‖^2)=∑' j:ℤ,‖wcoef x j‖^2 :=
    (Equiv.addRight (-k)).tsum_eq (fun j=>‖wcoef x j‖^2)
  rw [show (∑' j:ℤ,‖wcoef x (j-k)‖^2)=∑' j:ℤ,‖wcoef x j‖^2 by simpa [sub_eq_add_neg] using h]

/-- Young's inequality on the genuine Wiener Fourier completion in L2
(norm of the first multiplier in l1, second data in l2). -/
theorem norm2W_mul_le (x y:Wiener):norm2W (x*y)≤‖x‖*norm2W y := by
  let f:ℤ→Wiener:=fun k=>wmono k (wcoef x k)*y
  have hs:Summable f:=(wmono_summable x).mul_right y
  have hsum:(∑' k:ℤ,f k)=x*y := by
    exact ((wmono_hasSum x).mul_right y).tsum_eq
  have hsL:Summable (fun k:ℤ=>‖wToL2 (f k)‖) := by
    have h:(fun k:ℤ=>‖wToL2 (f k)‖)=(fun k=>‖wcoef x k‖*norm2W y):=by
      funext k
      exact norm2W_mono_mul (wcoef x k) k y
    rw [h]
    exact (wcoef_summable_norm x).mul_right _
  rw [←hsum,norm2W,wToL2.map_tsum hs]
  calc
    _ ≤ ∑' k:ℤ,‖wToL2 (f k)‖:=norm_tsum_le_tsum_norm hsL
    _ = ∑' k:ℤ,‖wcoef x k‖*norm2W y:=by
      apply tsum_congr
      intro k
      exact norm2W_mono_mul _ _ _
    _ = _:=by rw [tsum_mul_right,←wiener_norm_tsum]

/-- Exact sup-norm bound for a genuine finite polynomial multiplying
arbitrary Wiener data, by finite Parseval and completion density. -/
theorem norm2W_mul_circle_finite (p:Laurent)(x:Wiener)(B:ℝ)(hB:CircleBound p B):
    norm2W (wEmb p*x)≤B*norm2W x := by
  refine UniformSpace.Completion.induction_on x ?_ ?_
  · exact isClosed_le (norm2W_cont.comp (continuous_const.mul continuous_id))
      (continuous_const.mul norm2W_cont)
  · intro q
    change norm2W (wEmb p*wEmb q)≤B*norm2W (wEmb q)
    rw [←map_mul,norm2W_emb,norm2W_emb]
    exact finite_l2_multiplier p q B hB

lemma norm2W_mul_circle_right (p:Laurent)(x:Wiener)(B:ℝ)(hB:CircleBound p B):
    norm2W (x*wEmb p)≤B*norm2W x := by
  rw [mul_comm]
  exact norm2W_mul_circle_finite p x B hB

#print axioms wToL2_apply
#print axioms norm2W_mul_le
#print axioms norm2W_mul_circle_finite
end BaxterNLFT
end
