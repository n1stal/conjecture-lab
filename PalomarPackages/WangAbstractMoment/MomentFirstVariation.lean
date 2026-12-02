module
public import MomentCurve
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section
namespace WangMomentSharp
open Set Finset Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
variable {I:Type*} [Fintype I] [DecidableEq I]
variable {k:ℕ} {τ:I} {x:I→ℝ}

def merit (τ:I)(c:ℝ)(z:I→ℝ):ℝ:=z τ*(z τ-1)-c*momentSquareSum z

lemma merit_eq_zero (hx:MomentFeasible k τ x):merit τ (momentObjective τ x) x=0:=by
  unfold merit momentObjective
  field_simp [ne_of_gt (feasible_square_pos hx)]
  ring

lemma merit_nonpos (hx:MomentOptimizer k τ x)(y:I→ℝ)(hy:MomentFeasible k τ y):
    merit τ (momentObjective τ x) y≤0:=by
  have hm:=hx.2 y hy
  unfold momentObjective at hm
  have hQ:=feasible_square_pos hy
  apply sub_nonpos.mpr
  exact (div_le_iff₀ hQ).mp hm

def firstForm (τ:I)(c:ℝ)(x v:I→ℝ):ℝ:=(2*x τ-1)*v τ-2*c*(∑i,x i*v i)

lemma merit_hasDerivAt (τ:I)(c:ℝ)(z:ℝ→I→ℝ)(x v:I→ℝ)
    (hz:z 0=x)(hD:∀i,HasDerivAt (fun t=>z t i) (v i) 0):
    HasDerivAt (fun t=>merit τ c (z t)) (firstForm τ c x v) 0:=by
  have htop:= (hD τ).mul ((hD τ).sub_const 1)
  have hsq:HasDerivAt (fun t=>momentSquareSum (z t)) (∑i,2*x i*v i) 0:=by
    unfold momentSquareSum
    apply HasDerivAt.fun_sum
    intro i _
    convert (hD i).pow 2 using 1
    rw [hz]
    norm_num
  unfold merit firstForm
  convert htop.sub (hsq.const_mul c) using 1
  rw [hz,show (∑i,2*x i*v i)=2*(∑i,x i*v i) by simp [Finset.mul_sum,mul_assoc]]
  ring

theorem optimizer_first_variation (hx:MomentOptimizer k τ x)
    (hc:0<momentObjective τ x)(v:I→ℝ)
    (hmin:∀i,x i=-1→v i=0)(hm:∀j:Fin k,∑i,x i^(2*j.val+2)*v i=0):
    firstForm τ (momentObjective τ x) x v=0:=by
  obtain ⟨z,hz,hC,hD,hfix,hfeas⟩:=exists_tangent_curve hx.1 (optimizer_top hx)
    (objective_positive_top hx.1 hc) v hmin hm
  have hMax:IsLocalMax (fun t=>merit τ (momentObjective τ x) (z t)) 0:=by
    apply hfeas.mono
    intro t ht
    change merit τ (momentObjective τ x) (z t)≤merit τ (momentObjective τ x) (z 0)
    rw [hz,merit_eq_zero hx.1]
    exact merit_nonpos hx _ ht
  exact hMax.hasDerivAt_eq_zero (merit_hasDerivAt τ _ z x v hz hD)

/-- A positive optimizer has a unique largest coordinate. -/
theorem optimizer_top_unique (hx:MomentOptimizer k τ x)(hc:0<momentObjective τ x):
    ∀i≠τ,x i<x τ:=by
  intro i hi
  apply lt_of_le_of_ne (optimizer_top hx i)
  intro he
  let v:I→ℝ:=Pi.single τ 1-Pi.single i 1
  have ha:=objective_positive_top hx.1 hc
  have hmin:∀j,x j=-1→v j=0:=by
    intro j hj
    have h1:j≠τ:=by intro h;subst j;linarith
    have h2:j≠i:=by intro h;subst j;linarith
    simp [v,Pi.single_eq_of_ne h1,Pi.single_eq_of_ne h2]
  have hsum (f:I→ℝ):∑j,f j*v j=f τ-f i:=by
    unfold v
    simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
    simp [Pi.single_apply]
  have hm(j:Fin k):∑l,x l^(2*j.val+2)*v l=0:=by
    rw [hsum,he,sub_self]
  have h:=optimizer_first_variation hx hc v hmin hm
  rw [firstForm,hsum,he,sub_self,mul_zero,sub_zero] at h
  have hv:v τ=1:=by simp [v,Pi.single_eq_of_ne (Ne.symm hi)]
  rw [hv,mul_one] at h
  linarith

#print axioms optimizer_first_variation
#print axioms optimizer_top_unique
end
end WangMomentSharp
