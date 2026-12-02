module
public import MomentFirstVariation
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

@[expose] public section
namespace WangMomentSharp
open Set Finset Polynomial
noncomputable section
set_option linter.unusedSectionVars false
variable {I:Type*} [Fintype I] [DecidableEq I]
variable {k:ℕ} {τ:I} {x:I→ℝ}

def firstLinear (τ:I)(c:ℝ)(x:I→ℝ):(I→ℝ)→ₗ[ℝ]ℝ:=
  (2*x τ-1) • LinearMap.proj τ - (2*c) • ∑i,x i • LinearMap.proj i

lemma firstLinear_apply (τ:I)(c:ℝ)(x v:I→ℝ):firstLinear τ c x v=firstForm τ c x v:=by
  simp [firstLinear,firstForm]

def fullJac (k:ℕ)(x:I→ℝ):(I→ℝ)→ₗ[ℝ](Fin k→ℝ):=
  LinearMap.pi fun j=>∑i,(((2*j.val+3:ℕ):ℝ)*x i^(2*j.val+2)) • LinearMap.proj i

lemma fullJac_apply (k:ℕ)(x v:I→ℝ)(j:Fin k):
    fullJac k x v j=∑i,((2*j.val+3:ℕ):ℝ)*x i^(2*j.val+2)*v i:=by
  simp [fullJac]

def liftPivots (p:Fin k→I):(Fin k→ℝ)→ₗ[ℝ](I→ℝ):=
  LinearMap.pi (fun i=>if hi:i∈Set.range p then LinearMap.proj (Classical.choose hi) else 0)

lemma liftPivots_on (p:Fin k→I)(hp:Function.Injective p)(w:Fin k→ℝ)(j:Fin k):
    liftPivots p w (p j)=w j:=by
  unfold liftPivots
  rw [LinearMap.pi_apply,dite_eq_left (mem_range_self j),LinearMap.proj_apply]
  congr 1
  exact hp (Classical.choose_spec (mem_range_self j))

lemma liftPivots_off (p:Fin k→I)(w:Fin k→ℝ)(i:I)(hi:i∉Set.range p):
    liftPivots p w i=0:=by
  unfold liftPivots
  rw [LinearMap.pi_apply,dite_eq_right hi,LinearMap.zero_apply]

theorem fullJac_lift (p:Fin k→I)(hp:Function.Injective p)(x:I→ℝ)(w:Fin k→ℝ):
    fullJac k x (liftPivots p w)=pivotJac (x∘p) w:=by
  funext j
  rw [fullJac_apply,pivotJac_apply,pivot_sum_split p hp]
  simp_rw [liftPivots_on p hp w]
  have h:∑i∈outsidePivots p,((2*j.val+3:ℕ):ℝ)*x i^(2*j.val+2)*liftPivots p w i=0:=by
    apply Finset.sum_eq_zero
    intro i hi
    have hn:i∉Set.range p:=fun h=>(Finset.mem_sdiff.mp hi).2 ((mem_pivotSet p i).mpr h)
    rw [liftPivots_off p w i hn,mul_zero]
  rw [h,add_zero]
  rfl

def freeTangent (x v:I→ℝ):Prop:=∀i,x i=-1→v i=0

lemma firstLinear_kernel (hx:MomentOptimizer k τ x)(hc:0<momentObjective τ x)(v:I→ℝ)
    (hv:freeTangent x v)(hj:fullJac k x v=0):
    firstLinear τ (momentObjective τ x) x v=0:=by
  rw [firstLinear_apply]
  apply optimizer_first_variation hx hc v hv
  intro j
  have h:=congrFun hj j
  rw [fullJac_apply] at h
  simp only [Pi.zero_apply] at h
  simp_rw [mul_assoc,←Finset.mul_sum] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

/-- The first variation is a linear combination of the actual moment
Jacobian rows on the face fixing every minimum coordinate. -/
theorem exists_momentMultipliers (hx:MomentOptimizer k τ x)(hc:0<momentObjective τ x):
    ∃lam:Fin k→ℝ,∀v:I→ℝ,freeTangent x v→
      firstForm τ (momentObjective τ x) x v=∑j,lam j*fullJac k x v j:=by
  classical
  let c:=momentObjective τ x
  obtain ⟨p,hp,hP,hInj⟩:=exists_momentPivots hx.1 (optimizer_top hx)
    (objective_positive_top hx.1 hc)
  let A:=pivotJacEquiv (x∘p) (fun j=>(hP j).1) hInj
  let L:=firstLinear τ c x
  let G:=fullJac k x
  let P:=liftPivots p
  let ℓ: (Fin k→ℝ)→ₗ[ℝ]ℝ:=L.comp (P.comp A.symm.toLinearEquiv.toLinearMap)
  refine ⟨fun j=>ℓ (Pi.single j 1),?_⟩
  intro v hv
  let w:=P (A.symm (G v))
  have hfree:freeTangent x w:=by
    intro i hi
    have hn:i∉Set.range p:=by
      rintro ⟨j,rfl⟩
      linarith [(hP j).2]
    exact liftPivots_off p _ _ hn
  have hw:G w=G v:=by
    change fullJac k x (liftPivots p (A.symm (G v)))=G v
    rw [fullJac_lift p hp]
    exact A.apply_symm_apply (G v)
  have hT:freeTangent x (v-w):=by
    intro i hi
    simp [Pi.sub_apply,hv i hi,hfree i hi]
  have hK:G (v-w)=0:=by rw [map_sub,hw,sub_self]
  have hzero:=firstLinear_kernel hx hc (v-w) hT hK
  change L (v-w)=0 at hzero
  rw [map_sub,sub_eq_zero] at hzero
  rw [←firstLinear_apply]
  change L v=∑j,ℓ (Pi.single j 1)*G v j
  rw [hzero]
  change ℓ (G v)=_
  have he:G v=∑j,(G v j)•(Pi.single j (1:ℝ):Fin k→ℝ):=by
    funext j
    simp [Finset.sum_apply,Pi.single_apply,Pi.smul_apply]
  conv_lhs => rw [he,map_sum]
  simp [mul_comm]

lemma multipliers_coordinate (_hx:MomentOptimizer k τ x)(_hc:0<momentObjective τ x)
    (lam:Fin k→ℝ)(hlam:∀v:I→ℝ,freeTangent x v→
      firstForm τ (momentObjective τ x) x v=∑j,lam j*fullJac k x v j)
    (i:I)(hi:-1<x i):
    (if i=τ then 2*x τ-1 else 0)-2*momentObjective τ x*x i=
      ∑j,lam j*((2*j.val+3:ℕ):ℝ)*x i^(2*j.val+2):=by
  classical
  let v:I→ℝ:=Pi.single i 1
  have hfree:freeTangent x v:=by
    intro j hj
    have hn:j≠i:=by intro h;subst j;linarith
    simp [v,Pi.single_eq_of_ne hn]
  have h:=hlam v hfree
  have hs (f:I→ℝ):∑j,f j*v j=f i:=by simp [v,Pi.single_apply]
  unfold firstForm at h
  rw [hs] at h
  simp_rw [fullJac_apply,hs] at h
  by_cases e:i=τ
  · subst i;simpa [v,mul_assoc] using h
  · simpa [v,Pi.single_eq_of_ne (Ne.symm e),e,mul_assoc] using h

def multiplierPoly (lam:Fin k→ℝ)(c:ℝ):ℝ[X]:=
  ∑j:Fin k,C (-lam j*((2*j.val+3:ℕ):ℝ)/(2*c))*X^(j.val+1)

lemma multiplierPoly_eval (lam:Fin k→ℝ)(c y:ℝ):
    (multiplierPoly lam c).eval y=∑j,-lam j*((2*j.val+3:ℕ):ℝ)/(2*c)*y^(j.val+1):=by
  unfold multiplierPoly
  change (Polynomial.evalRingHom y) (∑j:Fin k,C (-lam j*((2*j.val+3:ℕ):ℝ)/(2*c))*X^(j.val+1))=_
  rw [map_sum]
  simp

lemma multiplierPoly_zero (lam:Fin k→ℝ)(c:ℝ):(multiplierPoly lam c).eval 0=0:=by
  simp [multiplierPoly_eval]

lemma multiplierPoly_degree (lam:Fin k→ℝ)(c:ℝ):(multiplierPoly lam c).natDegree≤k:=by
  unfold multiplierPoly
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

lemma multiplierPoly_R (lam:Fin k→ℝ)(c x:ℝ)(hc:c≠0):
    2*c*(x-(multiplierPoly lam c).eval (x^2))=
      2*c*x+∑j,lam j*((2*j.val+3:ℕ):ℝ)*x^(2*j.val+2):=by
  rw [multiplierPoly_eval,mul_sub,Finset.mul_sum,sub_eq_add_neg,←Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [←pow_mul,show 2*(j.val+1)=2*j.val+2 by omega]
  field_simp [hc]

#print axioms exists_momentMultipliers
#print axioms multiplierPoly_R
end
end WangMomentSharp
