module
public import FPIOuterModel
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
open scoped BigOperators Matrix Topology
open ContinuousLinearMap Filter Set
namespace A38FPI
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section

abbrev Row := S3→L[ℝ]ℝ
def Pj (j:Fin 3) : Row := ContinuousLinearMap.proj j
@[simp] theorem Pj_apply (j:Fin 3) (x:S3) : Pj j x=x j := rfl
def row (a b c:ℝ) : Row := a • Pj 0+b • Pj 1+c • Pj 2
@[simp] theorem row_apply (a b c:ℝ) (x:S3) :
    row a b c x=a*x 0+b*x 1+c*x 2 := by
  simp [row,smul_eq_mul]

def d3E (x:S3) : ℝ :=
  -Real.sin (x 1)*(1+Real.cos (x 1))*Real.sin (x 0-x 2)*(1+Real.cos (x 2))/4
def d3u (x:S3) : ℝ :=
  (Real.cos (x 1)*(1+Real.cos (x 1))-Real.sin (x 1)^2)*
    Real.cos (x 0-x 2)*(1+Real.cos (x 2))/4
def d3w (x:S3) : ℝ :=
  Real.sin (x 1)*(1+Real.cos (x 1))*
    (Real.sin (x 0-x 2)*(1+Real.cos (x 2))-
      Real.cos (x 0-x 2)*Real.sin (x 2))/4

def d2E (x:S3) : ℝ :=
  (Real.sin (x 1)^2*(1+Real.cos (x 2))*Real.cos (x 0-x 2)-
    (1+Real.cos (x 1))*Real.sin (x 2)*Real.sin (x 0-x 2))/2
def d2u (x:S3) : ℝ :=
  (2*Real.sin (x 1)*Real.cos (x 1)*(1+Real.cos (x 2))*Real.sin (x 0-x 2)-
    Real.sin (x 1)*Real.sin (x 2)*Real.cos (x 0-x 2))/2
def d2w (x:S3) : ℝ :=
  (Real.sin (x 1)^2*(-Real.sin (x 2)*Real.sin (x 0-x 2)-
      (1+Real.cos (x 2))*Real.cos (x 0-x 2))+
    (1+Real.cos (x 1))*(Real.cos (x 2)*Real.cos (x 0-x 2)+
      Real.sin (x 2)*Real.sin (x 0-x 2)))/2

private theorem g3_deriv (x:S3) :
    HasFDerivAt (fun y:S3=>g3 (y 0) (y 1) (y 2))
      (row (d3E x) (d3u x) (d3w x)) x := by
  have hE:HasFDerivAt (fun y:S3=>y 0) (Pj 0) x:=(Pj 0).hasFDerivAt
  have hu:HasFDerivAt (fun y:S3=>y 1) (Pj 1) x:=(Pj 1).hasFDerivAt
  have hw:HasFDerivAt (fun y:S3=>y 2) (Pj 2) x:=(Pj 2).hasFDerivAt
  have ha:=hE.sub hw
  have h:=(((hu.sin.mul (hu.cos.const_add 1)).mul ha.cos).mul (hw.cos.const_add 1)).const_mul (1/4:ℝ)
  convert h using 1
  · funext y;unfold g3;simp only [Pi.mul_apply,Pi.sub_apply];ring
  · ext y
    simp [d3E,d3u,d3w,smul_eq_mul]
    ring

private theorem g2_deriv (x:S3) :
    HasFDerivAt (fun y:S3=>g2 (y 0) (y 1) (y 2))
      (row (d2E x) (d2u x) (d2w x)) x := by
  have hE:HasFDerivAt (fun y:S3=>y 0) (Pj 0) x:=(Pj 0).hasFDerivAt
  have hu:HasFDerivAt (fun y:S3=>y 1) (Pj 1) x:=(Pj 1).hasFDerivAt
  have hw:HasFDerivAt (fun y:S3=>y 2) (Pj 2) x:=(Pj 2).hasFDerivAt
  have ha:=hE.sub hw
  have h1:=((hu.sin.mul hu.sin).mul (hw.cos.const_add 1)).mul ha.sin
  have h2:=(((hu.cos.const_add 1).mul hw.sin).mul ha.cos)
  have h:=(h1.add h2).const_mul (1/2:ℝ)
  convert h using 1
  · funext y;unfold g2;simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply];ring
  · ext y
    simp [d2E,d2u,d2w,smul_eq_mul]
    ring

def baseMap (x:S3) : S3 :=
  ![x 0-Real.sin (x 0),x 1-g3 (x 0) (x 1) (x 2),x 2-g2 (x 0) (x 1) (x 2)]
def desired (α:ℝ) : S3 := ![A α,b α,d α]
theorem step_base (α:ℝ) (x:S3) : step α x=baseMap x+desired α := by
  funext i;fin_cases i <;> simp [step,baseMap,desired] <;> ring

def baseJac (x:S3) : S3→L[ℝ]S3 :=
  ContinuousLinearMap.pi (![ (1-Real.cos (x 0)) • Pj 0,
    Pj 1-row (d3E x) (d3u x) (d3w x),
    Pj 2-row (d2E x) (d2u x) (d2w x)] : Fin 3→Row)

theorem baseJac_has (x:S3) : HasFDerivAt baseMap (baseJac x) x := by
  apply hasFDerivAt_pi''
  intro i
  fin_cases i
  · have hE:HasFDerivAt (fun y:S3=>y 0) (Pj 0) x:=(Pj 0).hasFDerivAt
    convert hE.sub hE.sin using 1
    · funext y; rfl
    · ext y; simp [baseJac,smul_eq_mul]; ring
  · have hu:HasFDerivAt (fun y:S3=>y 1) (Pj 1) x:=(Pj 1).hasFDerivAt
    convert hu.sub (g3_deriv x) using 1
    · funext y; rfl
    · ext y; simp [baseJac]
  · have hw:HasFDerivAt (fun y:S3=>y 2) (Pj 2) x:=(Pj 2).hasFDerivAt
    convert hw.sub (g2_deriv x) using 1
    · funext y; rfl
    · ext y; simp [baseJac]

theorem base_smooth : ContDiff ℝ 1 baseMap := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [baseMap,g3,g2] <;> fun_prop

theorem d3w_root (α:ℝ) : d3w (root α)=0 := by
  unfold d3w
  simp only [root,state3,Matrix.cons_val]
  rw [show 3*α-2*α=α by ring,Real.sin_two_mul α,cos_double]
  ring

theorem d3u_root (α:ℝ) :
    d3u (root α)=Real.cos α^5*(2*Real.cos (2*α)-1) := by
  unfold d3u
  simp only [root,state3,Matrix.cons_val]
  rw [show 3*α-2*α=α by ring]
  have h:Real.cos (2*α)*(1+Real.cos (2*α))-Real.sin (2*α)^2=
    (2*Real.cos (2*α)-1)*(1+Real.cos (2*α)):=by
    nlinarith [Real.sin_sq_add_cos_sq (2*α)]
  rw [h,cos_double]
  ring

theorem d2w_root (α:ℝ) :
    d2w (root α)=Real.cos α^3*(2*Real.cos (2*α)-1) := by
  unfold d2w
  simp only [root,state3,Matrix.cons_val]
  rw [show 3*α-2*α=α by ring,Real.sin_two_mul α,cos_double]
  linear_combination (-2*Real.cos α^3*(2*Real.sin α^2+1))*(Real.sin_sq_add_cos_sq α)

def diag0 (α:ℝ):ℝ:=1-Real.cos (3*α)
def diag1 (α:ℝ):ℝ:=1-Real.cos α^5*(2*Real.cos (2*α)-1)
def diag2 (α:ℝ):ℝ:=1-Real.cos α^3*(2*Real.cos (2*α)-1)
def off10 (α:ℝ):ℝ:= -d3E (root α)
def off20 (α:ℝ):ℝ:= -d2E (root α)
def off21 (α:ℝ):ℝ:= -d2u (root α)

theorem triangular_action (α:ℝ) (x:S3) :
    baseJac (root α) x =
      ![diag0 α*x 0,off10 α*x 0+diag1 α*x 1,
        off20 α*x 0+off21 α*x 1+diag2 α*x 2] := by
  funext i
  fin_cases i <;> simp [baseJac,row,diag0,diag1,diag2,off10,off20,off21,
    d3w_root,d3u_root,d2w_root,smul_eq_mul] <;>
    simp [root,state3] <;> ring

theorem diag_bounds (α:ℝ) (h0:0≤α) (hα:α<Real.pi/6) :
    (0≤diag0 α ∧ diag0 α<1) ∧ (0≤diag1 α ∧ diag1 α<1) ∧
      (0≤diag2 α ∧ diag2 α<1) := by
  have hc:=path_cos_pos α h0 hα
  have hc3:0<Real.cos (3*α):=Real.cos_pos_of_mem_Ioo (by constructor <;> linarith [Real.pi_pos])
  have hc2:1/2<Real.cos (2*α):=by
    rw [←Real.cos_pi_div_three]
    apply Real.cos_lt_cos_of_nonneg_of_le_pi <;> linarith [Real.pi_pos]
  have hp:0<2*Real.cos (2*α)-1:=by linarith
  have hle:2*Real.cos (2*α)-1≤1:=by linarith [Real.cos_le_one (2*α)]
  have h5:Real.cos α^5≤1:=pow_le_one₀ hc.le (Real.cos_le_one α)
  have h3:Real.cos α^3≤1:=pow_le_one₀ hc.le (Real.cos_le_one α)
  have h1pos:=mul_pos (pow_pos hc 5) hp
  have h2pos:=mul_pos (pow_pos hc 3) hp
  have h1le:Real.cos α^5*(2*Real.cos (2*α)-1)≤1:=by nlinarith [mul_le_mul h5 hle hp.le (by norm_num:0≤(1:ℝ))]
  have h2le:Real.cos α^3*(2*Real.cos (2*α)-1)≤1:=by nlinarith [mul_le_mul h3 hle hp.le (by norm_num:0≤(1:ℝ))]
  unfold diag0 diag1 diag2
  exact ⟨⟨sub_nonneg.mpr (Real.cos_le_one _),by linarith⟩,
    ⟨sub_nonneg.mpr h1le,by linarith⟩,⟨sub_nonneg.mpr h2le,by linarith⟩⟩

def scaleL (r:ℝ) : S3→L[ℝ]S3 :=
  ContinuousLinearMap.pi (![Pj 0,r • Pj 1,r^2 • Pj 2] : Fin 3→Row)
def unscaleL (r:ℝ) : S3→L[ℝ]S3 :=
  ContinuousLinearMap.pi (![Pj 0,r⁻¹ • Pj 1,(r^2)⁻¹ • Pj 2] : Fin 3→Row)

theorem scale_unscale (r:ℝ) (hr:r≠0) (x:S3) :
    scaleL r (unscaleL r x)=x := by
  funext i;fin_cases i <;> simp [scaleL,unscaleL,smul_eq_mul] <;> field_simp [hr]
theorem unscale_scale (r:ℝ) (hr:r≠0) (x:S3) :
    unscaleL r (scaleL r x)=x := by
  funext i;fin_cases i <;> simp [scaleL,unscaleL,smul_eq_mul] <;> field_simp [hr]

def scaledBase (r:ℝ) (x:S3) : S3 := scaleL r (baseMap (unscaleL r x))
theorem scaled_smooth (r:ℝ) : ContDiff ℝ 1 (scaledBase r) := by
  exact (scaleL r).contDiff.comp (base_smooth.comp (unscaleL r).contDiff)

theorem scaled_deriv (r α:ℝ) (hr:r≠0) :
    fderiv ℝ (scaledBase r) (scaleL r (root α))=
      (scaleL r).comp ((baseJac (root α)).comp (unscaleL r)) := by
  let y:=scaleL r (root α)
  have hh:=baseJac_has (unscaleL r y)
  have h:=((scaleL r).hasFDerivAt.comp y (hh.comp y (unscaleL r).hasFDerivAt)).fderiv
  change fderiv ℝ (scaledBase r) y=
    (scaleL r).comp ((baseJac (unscaleL r y)).comp (unscaleL r)) at h
  rw [show unscaleL r y=root α by exact unscale_scale r hr _] at h
  exact h

theorem scaled_action (r α:ℝ) (hr:r≠0) (x:S3) :
    ((scaleL r).comp ((baseJac (root α)).comp (unscaleL r))) x =
      ![diag0 α*x 0,r*off10 α*x 0+diag1 α*x 1,
        r^2*off20 α*x 0+r*off21 α*x 1+diag2 α*x 2] := by
  simp only [ContinuousLinearMap.comp_apply,triangular_action]
  funext i;fin_cases i <;> simp [scaleL,unscaleL,smul_eq_mul] <;>
    field_simp [hr] <;> ring

/-- A diagonal scaling makes the actual derivative a strict contraction.
No spectral-radius postulate is used. -/
theorem scale_contraction (α:ℝ) (h0:0≤α) (hα:α<Real.pi/6) :
    ∃ r:ℝ,0<r ∧ ‖fderiv ℝ (scaledBase r) (scaleL r (root α))‖<1 := by
  obtain ⟨hA,hB,hC⟩:=diag_bounds α h0 hα
  let D:=max (diag0 α) (max (diag1 α) (diag2 α))
  let M:=1+|off10 α| +|off20 α| +|off21 α|
  have hd0:diag0 α≤D:=le_max_left _ _
  have hd1:diag1 α≤D:=(le_max_left _ _).trans (le_max_right _ _)
  have hd2:diag2 α≤D:=(le_max_right _ _).trans (le_max_right _ _)
  have hD0:0≤D:=hA.1.trans hd0
  have hD1:D<1:=by simp [D,max_lt_iff,hA.2,hB.2,hC.2]
  have hM:0<M:=by dsimp [M]; positivity
  let r:ℝ:=(1-D)/(4*M)
  have hr:0<r:=div_pos (sub_pos.mpr hD1) (by positivity)
  have hr1:r≤1:=by
    dsimp [r];rw [div_le_one (by positivity:0<4*M)]
    dsimp [M]
    linarith [abs_nonneg (off10 α),abs_nonneg (off20 α),abs_nonneg (off21 α)]
  have hbudget:r*M=(1-D)/4:=by dsimp [r];field_simp [hM.ne']
  have hq:0≤(1+D)/2:=by positivity
  have hab1:r*|off10 α|≤(1-D)/4:=by
    rw [←hbudget]
    apply mul_le_mul_of_nonneg_left _ hr.le
    dsimp [M];linarith [abs_nonneg (off20 α),abs_nonneg (off21 α)]
  have hab2:r^2*|off20 α| +r*|off21 α|≤(1-D)/4:=by
    rw [←hbudget]
    have hrr:r^2≤r:=by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr1)]
    calc
      _ ≤ r*|off20 α| +r*|off21 α| :=
        add_le_add (mul_le_mul_of_nonneg_right hrr (abs_nonneg (off20 α))) le_rfl
      _ = r*(|off20 α| +|off21 α|):=by ring
      _ ≤ r*M:=by
        apply mul_le_mul_of_nonneg_left _ hr.le
        dsimp [M];linarith [abs_nonneg (off10 α)]
  refine ⟨r,hr,?_⟩
  rw [scaled_deriv _ _ hr.ne']
  apply lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ hq ?_) (by linarith)
  intro x
  rw [scaled_action _ _ hr.ne']
  apply (pi_norm_le_iff_of_nonneg (by positivity:0≤((1+D)/2)*‖x‖)).mpr
  intro i
  have hx0:|x 0|≤‖x‖:=by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 0
  have hx1:|x 1|≤‖x‖:=by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 1
  have hx2:|x 2|≤‖x‖:=by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 2
  fin_cases i
  · change ‖diag0 α*x 0‖≤_
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hA.1]
    calc
      _ ≤ diag0 α*‖x‖ :=mul_le_mul_of_nonneg_left hx0 hA.1
      _ ≤ ((1+D)/2)*‖x‖:=mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · change ‖r*off10 α*x 0+diag1 α*x 1‖≤_
    rw [Real.norm_eq_abs]
    calc
      _ ≤ |r*off10 α*x 0| +|diag1 α*x 1| :=abs_add_le _ _
      _ ≤ (r*|off10 α|)*‖x‖+diag1 α*‖x‖ :=by
        simp only [abs_mul,abs_of_pos hr,abs_of_nonneg hB.1]
        exact add_le_add (mul_le_mul_of_nonneg_left hx0 (by positivity))
          (mul_le_mul_of_nonneg_left hx1 hB.1)
      _ = (r*|off10 α| +diag1 α)*‖x‖:=by ring
      _ ≤ ((1+D)/2)*‖x‖:=mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · change ‖r^2*off20 α*x 0+r*off21 α*x 1+diag2 α*x 2‖≤_
    rw [Real.norm_eq_abs]
    calc
      _ ≤ (|r^2*off20 α*x 0| +|r*off21 α*x 1|)+|diag2 α*x 2| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (r^2*|off20 α|)*‖x‖+(r*|off21 α|)*‖x‖+diag2 α*‖x‖:=by
        simp only [abs_mul,abs_pow,abs_of_pos hr,abs_of_nonneg hC.1]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx0 (by positivity))
          (mul_le_mul_of_nonneg_left hx1 (by positivity))) (mul_le_mul_of_nonneg_left hx2 hC.1)
      _ = (r^2*|off20 α| +r*|off21 α| +diag2 α)*‖x‖:=by ring
      _ ≤ ((1+D)/2)*‖x‖:=mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

#print axioms triangular_action
#print axioms scale_contraction
end
end A38FPI
