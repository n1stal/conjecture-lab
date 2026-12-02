module
public import MomentPivot
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section
namespace WangMomentSharp
open Set Finset Filter Topology
noncomputable section
set_option linter.unusedSectionVars false

variable {I:Type*} [Fintype I] [DecidableEq I]
variable {k:ℕ}

def pivotSet (p:Fin k→I):Finset I:=Finset.univ.image p

def outsidePivots (p:Fin k→I):Finset I:=univ\pivotSet p

lemma mem_pivotSet (p:Fin k→I)(i:I):i∈pivotSet p↔i∈Set.range p:=by simp [pivotSet]

lemma pivot_sum_split (p:Fin k→I)(hp:Function.Injective p)(f:I→ℝ):
    ∑i,f i=(∑j,f (p j))+∑i∈outsidePivots p,f i:=by
  have h:∑i∈pivotSet p,f i=∑j:Fin k,f (p j):=by
    unfold pivotSet
    rw [Finset.sum_image (fun _ _ _ _ he=>hp he)]
  rw [←h,add_comm]
  exact (Finset.sum_sdiff (show pivotSet p⊆univ from subset_univ _) (f:=f)).symm

def momentTarget (p:Fin k→I)(x v:I→ℝ)(t:ℝ):Fin k→ℝ:=
  fun j=>-(∑i∈outsidePivots p,(x i+t*v i)^(2*j.val+3))

lemma target_at_zero (p:Fin k→I)(hp:Function.Injective p)(x v:I→ℝ)
    (hm:∀j:Fin k,∑i,x i^(2*j.val+3)=0):
    momentTarget p x v 0=pivotMoments (x∘p):=by
  funext j
  unfold momentTarget pivotMoments
  simp only [zero_mul,add_zero,Function.comp_apply]
  have H:=pivot_sum_split p hp (fun i=>x i^(2*j.val+3))
  rw [hm j] at H
  linarith

lemma affine_hasDeriv (a v:ℝ)(t:ℝ):HasDerivAt (fun s=>a+s*v) v t:=by
  simpa using ((hasDerivAt_id t).mul_const v).const_add a

lemma target_hasDerivAt (p:Fin k→I)(hp:Function.Injective p)(x v:I→ℝ)
    (hm:∀j:Fin k,∑i,x i^(2*j.val+2)*v i=0):
    HasDerivAt (momentTarget p x v) (pivotJac (x∘p) (v∘p)) 0:=by
  apply hasDerivAt_pi.mpr
  intro j
  unfold momentTarget
  have H:HasDerivAt (fun t=>∑i∈outsidePivots p,(x i+t*v i)^(2*j.val+3))
      (∑i∈outsidePivots p,((2*j.val+3:ℕ):ℝ)*x i^(2*j.val+2)*v i) 0:=by
    apply HasDerivAt.fun_sum
    intro i hi
    convert (affine_hasDeriv (x i) (v i) 0).pow (2*j.val+3) using 1
    simp [show 2*j.val+3-1=2*j.val+2 by omega]
  have he:-(∑i∈outsidePivots p,((2*j.val+3:ℕ):ℝ)*x i^(2*j.val+2)*v i)=
      pivotJac (x∘p) (v∘p) j:=by
    rw [pivotJac_apply]
    simp only [Function.comp_apply]
    have hh:=pivot_sum_split p hp (fun i=>x i^(2*j.val+2)*v i)
    rw [hm j] at hh
    simp_rw [mul_assoc,←Finset.mul_sum]
    have h2:=congrArg (fun z:ℝ=>((2*j.val+3:ℕ):ℝ)*z) hh
    simp only [mul_zero,mul_add] at h2
    linarith
  rw [←he]
  exact H.neg

lemma target_contDiff (p:Fin k→I)(x v:I→ℝ):
    ContDiff ℝ 2 (momentTarget p x v):=by
  unfold momentTarget
  fun_prop

def insertPivots (p:Fin k→I)(x v:I→ℝ)(w:ℝ→Fin k→ℝ)(t:ℝ)(i:I):ℝ:=
    if hi:i∈Set.range p then w t (Classical.choose hi) else x i+t*v i

lemma insertPivots_on (p:Fin k→I)(hp:Function.Injective p)(x v:I→ℝ)(w:ℝ→Fin k→ℝ)(t:ℝ)(j:Fin k):
    insertPivots p x v w t (p j)=w t j:=by
  unfold insertPivots
  rw [dite_eq_left (mem_range_self j)]
  congr 1
  exact hp (Classical.choose_spec (mem_range_self j))

lemma insertPivots_off (p:Fin k→I)(x v:I→ℝ)(w:ℝ→Fin k→ℝ)(t:ℝ)(i:I)
    (hi:i∉Set.range p):insertPivots p x v w t i=x i+t*v i:=dite_eq_right hi

/-- Every tangent satisfying the actual source moment Jacobian equations
is realized by a smooth feasible curve, fixing all minimum coordinates. -/
theorem exists_tangent_curve {τ:I}{x:I→ℝ}
    (hx:MomentFeasible k τ x)(ht:∀i,x i≤x τ)(ha:1<x τ)
    (v:I→ℝ)(hmin:∀i,x i=-1→v i=0)
    (hm:∀j:Fin k,∑i,x i^(2*j.val+2)*v i=0):
    ∃z:ℝ→I→ℝ,z 0=x ∧ ContDiffAt ℝ 2 z 0 ∧
      (∀i,HasDerivAt (fun t=>z t i) (v i) 0) ∧
      (∀i,x i=-1→∀t,z t i=-1) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), MomentFeasible k τ (z t):=by
  classical
  obtain ⟨p,hp,hP,hInj⟩:=exists_momentPivots hx ht ha
  let r:Fin k→ℝ:=x∘p
  let A:=pivotJacEquiv r (fun j=>(hP j).1) hInj
  have hF:HasFDerivAt pivotMoments (A: (Fin k→ℝ)→L[ℝ](Fin k→ℝ)) r:=
    pivotMoments_hasFDerivAt r
  have hC:ContDiffAt ℝ 2 pivotMoments r:=pivotMoments_contDiff.contDiffAt
  let hS:=hC.hasStrictFDerivAt hF (by norm_num)
  let inv:=hS.localInverse pivotMoments A r
  let target:=momentTarget p x v
  have ht0:target 0=pivotMoments r:=target_at_zero p hp x v hx.2.2.2
  have htD:HasDerivAt target (A (v∘p)) 0:=target_hasDerivAt p hp x v hm
  let w:=inv∘target
  have hw0:w 0=r:=by
    change inv (target 0)=r
    rw [ht0]
    exact hS.localInverse_apply_image
  have hwD:HasDerivAt w (v∘p) 0:=by
    have hD := hS.to_localInverse.hasFDerivAt
    rw [←ht0] at hD
    simpa [w,inv] using hD.comp_hasDerivAt 0 htD
  have hinv:ContDiffAt ℝ 2 inv (pivotMoments r):=hC.to_localInverse hF (by norm_num)
  have hwC:ContDiffAt ℝ 2 w 0:=by
    rw [←ht0] at hinv
    exact hinv.comp 0 (target_contDiff p x v).contDiffAt
  let z:=insertPivots p x v w
  have hz0:z 0=x:=by
    funext i
    by_cases hi:i∈Set.range p
    · obtain ⟨j,rfl⟩:=hi
      rw [show z=insertPivots p x v w from rfl,insertPivots_on p hp x v w,hw0]
      rfl
    · rw [show z=insertPivots p x v w from rfl,insertPivots_off p x v w _ _ hi]
      ring
  have hzD(i:I):HasDerivAt (fun t=>z t i) (v i) 0:=by
    by_cases hi:i∈Set.range p
    · obtain ⟨j,rfl⟩:=hi
      simp only [z,insertPivots_on p hp x v w]
      exact (hasDerivAt_pi.mp hwD) j
    · simp only [z,insertPivots_off p x v w _ _ hi]
      exact affine_hasDeriv _ _ _
  have hzC:ContDiffAt ℝ 2 z 0:=by
    apply contDiffAt_pi.mpr
    intro i
    by_cases hi:i∈Set.range p
    · obtain ⟨j,rfl⟩:=hi
      simp only [z,insertPivots_on p hp x v w]
      exact (contDiffAt_pi.mp hwC) j
    · simp only [z,insertPivots_off p x v w _ _ hi]
      fun_prop
  have hzMin(i:I)(hi:x i=-1)(t:ℝ):z t i=-1:=by
    have hnot:i∉Set.range p:=by
      rintro ⟨j,rfl⟩
      linarith [(hP j).2]
    rw [show z=insertPivots p x v w from rfl,insertPivots_off p x v w _ _ hnot,hi,hmin i hi,mul_zero,add_zero]
  have heMom:∀ᶠ t in 𝓝 (0:ℝ),pivotMoments (w t)=target t:=by
    have H:=hS.eventually_right_inverse
    rw [←ht0] at H
    exact htD.continuousAt.eventually H
  have hLB:∀ᶠ t in 𝓝 (0:ℝ),∀i,-1≤z t i:=by
    apply eventually_all.mpr
    intro i
    by_cases hi:x i=-1
    · exact Filter.Eventually.of_forall fun t=>le_of_eq (hzMin i hi t).symm
    · have hlt:-1<x i:=lt_of_le_of_ne (hx.1 i) (Ne.symm hi)
      have h0:z 0 i=x i:=congrFun hz0 i
      exact ((continuousAt_const.eventually_lt (hzD i).continuousAt) (h0.symm ▸ hlt)).mono
        (fun _ h=>h.le)
  have hTop:∀ᶠ t in 𝓝 (0:ℝ),1≤z t τ:=by
    have h0:z 0 τ=x τ:=congrFun hz0 τ
    exact ((continuousAt_const.eventually_lt (hzD τ).continuousAt) (h0.symm ▸ ha)).mono (fun _ h=>h.le)
  refine ⟨z,hz0,hzC,hzD,hzMin,?_⟩
  filter_upwards [heMom,hLB,hTop] with t ht hL hT
  refine ⟨hL,?_,hT,?_⟩
  · obtain ⟨i,hi⟩:=hx.2.1
    exact ⟨i,hzMin i hi t⟩
  · intro j
    rw [pivot_sum_split p hp (fun i=>z t i^(2*j.val+3))]
    have h1: ∑l,z t (p l)^(2*j.val+3)=pivotMoments (w t) j:=by
      unfold pivotMoments
      simp only [z,insertPivots_on p hp x v w]
    have h2:∑i∈outsidePivots p,z t i^(2*j.val+3)= -target t j:=by
      unfold target momentTarget
      rw [neg_neg]
      apply Finset.sum_congr rfl
      intro i hi
      rw [show z=insertPivots p x v w from rfl,insertPivots_off p x v w _ _ (fun h=> (Finset.mem_sdiff.mp hi).2 ((mem_pivotSet p i).mpr h))]
    rw [h1,h2,ht,add_neg_cancel]

#print axioms exists_tangent_curve
end
end WangMomentSharp
