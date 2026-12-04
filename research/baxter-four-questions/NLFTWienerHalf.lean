module
public import NLFTWienerCoeff
public import NLFTHalfProject

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators
open Filter UniformSpace
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

def wHalfNeg (x:Wiener):Wiener:=wproject (fun j=>j<0) x+wscalar (wcoef x 0/2)

lemma wscalar_cont:Continuous (fun c:ℂ=>wscalar c) := by
  have he:(fun c:ℂ=>wscalar c)=(fun c:ℂ=>c • (1:Wiener)):=by
    funext c
    rw [wscalar_smul,mul_one]
  rw [he]
  exact continuous_id.smul continuous_const

@[fun_prop] lemma wHalfNeg_cont:Continuous wHalfNeg := by
  unfold wHalfNeg
  exact (wproject_cont _).add (wscalar_cont.comp ((wcoef_cont 0).div_const _))

@[simp] lemma wHalfNeg_emb (p:Laurent):wHalfNeg (wEmb p)=wEmb (halfNeg p) := by
  unfold wHalfNeg halfNeg
  rw [wproject_emb,wcoef_emb,map_add]

lemma wcoef_halfNeg (x:Wiener)(j:ℤ):
    wcoef (wHalfNeg x) j=if j<0 then wcoef x j else if j=0 then wcoef x 0/2 else 0 := by
  unfold wHalfNeg
  rw [wcoef_add,wcoef_project,wcoef_wscalar]
  by_cases h:j<0
  · have hn:(0:ℤ)≠j:=by omega
    simp [h,hn]
  · by_cases hz:j=0 <;> simp [h,hz,eq_comm]

lemma wHalfNeg_support (x:Wiener):WSupport (wHalfNeg x) (fun j=>j≤0) := by
  intro j hj
  rw [wcoef_halfNeg,ite_eq_right (by omega),ite_eq_right (by omega)]

theorem wHalfNeg_complete (x:Wiener)(hx:wreflect x=x):
    wHalfNeg x+wreflect (wHalfNeg x)=x := by
  apply wcoef_ext
  intro j
  have hr (k:ℤ):star (wcoef x (-k))=wcoef x k:=by rw [←wcoef_reflect,hx]
  rw [wcoef_add,wcoef_reflect,wcoef_halfNeg,wcoef_halfNeg]
  rcases lt_trichotomy j 0 with hj|hj|hj
  · rw [ite_eq_left hj,ite_eq_right (by omega),ite_eq_right (by omega),star_zero,add_zero]
  · subst j
    change wcoef x 0/2+star (wcoef x 0/2)=wcoef x 0
    have h:star (wcoef x 0)=wcoef x 0:=by simpa using hr 0
    have hdiv:star (wcoef x 0/2)=wcoef x 0/2:=by
      change (starRingEnd ℂ) (wcoef x 0/2)=_
      rw [map_div₀]
      change star (wcoef x 0)/(starRingEnd ℂ) (2:ℂ)=_
      rw [h,map_ofNat]
    rw [hdiv]
    ring
  · rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),zero_add,hr]

lemma star_self_real (z:ℂ)(h:star z=z):z=(z.re:ℂ) := by
  apply Complex.ext
  · simp
  · have H:=congrArg Complex.im h
    change ((starRingEnd ℂ) z).im=z.im at H
    rw [Complex.conj_im] at H
    simp only [Complex.ofReal_im]
    linarith

lemma halfNeg_zero_real (x:Wiener)(hx:wreflect x=x):
    wcoef (wHalfNeg x) 0=( (wcoef (wHalfNeg x) 0).re:ℂ) := by
  have h:star (wcoef x 0)=wcoef x 0:=by
    have H:=congrArg (fun y:Wiener=>wcoef y 0) hx
    rw [wcoef_reflect,neg_zero] at H
    exact H
  have hr:=star_self_real _ h
  rw [wcoef_halfNeg]
  change wcoef x 0/2=(((wcoef x 0/2).re):ℂ)
  rw [hr,show (2:ℂ)=((2:ℝ):ℂ) by norm_num,←Complex.ofReal_div,Complex.ofReal_re]

def wreflectHom:Wiener→+*Wiener where
  toFun:=wreflect
  map_zero':=wreflect_zero
  map_one':=wreflect_one
  map_add':=wreflect_add
  map_mul':=wreflect_mul

def wreflectCont:ContinuousAddMonoidHom Wiener Wiener where
  toAddMonoidHom:=wreflect
  continuous_toFun:=wreflect_cont

#print axioms wHalfNeg_complete
#print axioms halfNeg_zero_real
end BaxterNLFT
end
