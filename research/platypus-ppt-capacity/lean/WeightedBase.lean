module
public import PlatypusChannel
import Mathlib.Tactic.FieldSimp
@[expose] public section
open Matrix Finset Complex
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder
namespace PlatypusPPT
namespace General
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option maxRecDepth 4000
set_option maxHeartbeats 2400000

variable {m:ℕ}
abbrev Coeff (m:ℕ):Type:=Fin m→ℝ

/-- Actual general O-channel Kraus operators with arbitrary real
flag-to-label and label-to-flag amplitudes. Choosing a_i=sqrt q_i
and b_i=1 is precisely Eq. (30) of Leditzky et al. -/
def kraus (a b:Coeff m) (i:Fin m):Op (Label m):=
  (a i:ℂ) • matrixUnit (some i) none+(b i:ℂ) • matrixUnit none (some i)
def wc (a b:Coeff m):QMap (Label m) (Label m):=∑i:Fin m,adMap (kraus a b i)

theorem wc_CP (a b:Coeff m):CP (wc a b):=by
  unfold wc;apply CP.sum;intro i _;exact adMap_CP _

theorem kraus_expand (a b:Coeff m) (i:Fin m) (X:Op (Label m)):
    adMap (kraus a b i) X=
      (((a i:ℂ)*(a i:ℂ))*X none none) • matrixUnit (some i) (some i)+
      (((a i:ℂ)*(b i:ℂ))*X none (some i)) • matrixUnit (some i) none+
      (((b i:ℂ)*(a i:ℂ))*X (some i) none) • matrixUnit none (some i)+
      (((b i:ℂ)*(b i:ℂ))*X (some i) (some i)) • matrixUnit none none:=by
  let U:Op (Label m):=matrixUnit (some i) none
  let V:Op (Label m):=matrixUnit none (some i)
  let c:ℂ:=(a i:ℂ);let d:ℂ:=(b i:ℂ)
  have hc:star c=c:=by simp[c,Complex.star_def]
  have hd:star d=d:=by simp[d,Complex.star_def]
  change (c • U+d • V)*X*(c • U+d • V)ᴴ=_
  rw[Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Matrix.conjTranspose_smul,hc,hd]
  simp only[Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have e1:U*X*Uᴴ=X none none • matrixUnit (some i) (some i):=unit_sandwich _ _ _ _ _
  have e2:U*X*Vᴴ=X none (some i) • matrixUnit (some i) none:=unit_sandwich _ _ _ _ _
  have e3:V*X*Uᴴ=X (some i) none • matrixUnit none (some i):=unit_sandwich _ _ _ _ _
  have e4:V*X*Vᴴ=X (some i) (some i) • matrixUnit none none:=unit_sandwich _ _ _ _ _
  rw[e1,e2,e3,e4]
  ext p q
  simp only[Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,c,d]
  ring

theorem wc_ff (a b:Coeff m) (X:Op (Label m)):wc a b X none none=
    ∑i:Fin m,(b i:ℂ)*(b i:ℂ)*X (some i) (some i):=by
  simp[wc,LinearMap.sum_apply,Matrix.sum_apply,kraus_expand,matrixUnit_apply]
theorem wc_if (a b:Coeff m) (X:Op (Label m)) (i:Fin m):wc a b X (some i) none=
    (a i:ℂ)*(b i:ℂ)*X none (some i):=by
  simp[wc,LinearMap.sum_apply,Matrix.sum_apply,kraus_expand,matrixUnit_apply,mul_ite,Finset.sum_ite_eq]
theorem wc_fi (a b:Coeff m) (X:Op (Label m)) (i:Fin m):wc a b X none (some i)=
    (b i:ℂ)*(a i:ℂ)*X (some i) none:=by
  simp[wc,LinearMap.sum_apply,Matrix.sum_apply,kraus_expand,matrixUnit_apply,mul_ite,Finset.sum_ite_eq]
theorem wc_ij (a b:Coeff m) (X:Op (Label m)) (i j:Fin m):wc a b X (some i) (some j)=
    if i=j then (a i:ℂ)*(a i:ℂ)*X none none else 0:=by
  by_cases h:i=j
  · subst j;simp[wc,LinearMap.sum_apply,Matrix.sum_apply,kraus_expand,matrixUnit_apply,mul_ite,Finset.sum_ite_eq]
  · simp[wc,LinearMap.sum_apply,Matrix.sum_apply,kraus_expand,matrixUnit_apply,mul_ite,h]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hl:i=l
    · subst l; simp[h,Ne.symm h]
    · simp[hl]

theorem wc_trace (a b:Coeff m) (X:Op (Label m)):(wc a b X).trace=
    (∑i:Fin m,(a i:ℂ)*(a i:ℂ))*X none none+
       ∑i:Fin m,(b i:ℂ)*(b i:ℂ)*X (some i) (some i):=by
  simp only[Matrix.trace,Matrix.diag,Fintype.sum_option,wc_ff,wc_ij,ite_true,Finset.sum_mul]
  rw[add_comm]

theorem wc_TP (a b:Coeff m) (ha:∑i:Fin m,a i*a i=1) (hb:∀i,b i*b i=1):TP (wc a b):=by
  intro X;rw[wc_trace]
  have ha':(∑i:Fin m,(a i:ℂ)*(a i:ℂ))=1:=by exact_mod_cast ha
  have hb' (i:Fin m):(b i:ℂ)*(b i:ℂ)=1:=by exact_mod_cast hb i
  simp[ha',hb',Matrix.trace,Matrix.diag,Fintype.sum_option]

def probability (q:Coeff m):Prop:=(∀i,0≤q i) ∧ ∑i,q i=1
def flagAmplitude (q:Coeff m):Coeff m:=fun i=>Real.sqrt (q i)
def labelAmplitude (m:ℕ):Coeff m:=fun _=>1
def actual (q:Coeff m):QMap (Label m) (Label m):=wc (flagAmplitude q) (labelAmplitude m)

theorem actual_CP (q:Coeff m):CP (actual q):=wc_CP _ _
theorem actual_TP{q:Coeff m}(hq:probability q):TP (actual q):=by
  unfold actual;apply wc_TP
  · unfold flagAmplitude
    calc
      _=∑i:Fin m,q i:=sum_congr rfl (fun i _=>by rw[←pow_two,Real.sq_sqrt (hq.1 i)])
      _=1:=hq.2
  · intro i;simp[labelAmplitude]


#print axioms wc_CP
#print axioms actual_TP

end
end General
end PlatypusPPT
