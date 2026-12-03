module
public import WeightedBase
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
def wcDiag (a b:Coeff m):QMap (Label m) (Label m):=∑i:Fin m,(
    measurePrepare (matrixUnit none none) (((a i:ℂ)*(a i:ℂ)) • matrixUnit (some i) (some i))+
    measurePrepare (matrixUnit (some i) (some i)) (((b i:ℂ)*(b i:ℂ)) • matrixUnit none none))

theorem wcDiag_CP (a b:Coeff m):CP (wcDiag a b):=by
  unfold wcDiag;apply CP.sum;intro i _
  apply CP.add
  · apply measurePrepare_CP (unit_diag_psd none)
    rw[←Complex.ofReal_mul];exact psd_smul_real (unit_diag_psd (some i)) (mul_self_nonneg _)
  · apply measurePrepare_CP (unit_diag_psd (some i))
    rw[←Complex.ofReal_mul];exact psd_smul_real (unit_diag_psd none) (mul_self_nonneg _)

theorem wcDiag_apply (a b:Coeff m) (X:Op (Label m)):wcDiag a b X=
    ∑i:Fin m, ((((a i:ℂ)*(a i:ℂ))*X none none) • matrixUnit (some i) (some i)+
      (((b i:ℂ)*(b i:ℂ))*X (some i) (some i)) • matrixUnit none none):=by
  unfold wcDiag
  simp only[LinearMap.sum_apply,LinearMap.add_apply,measurePrepare,LinearMap.coe_mk,AddHom.coe_mk]
  have h (i:Label m):(matrixUnit i i*X).trace=X i i:=by rw[Matrix.trace_mul_comm,trace_mul_unit]
  simp only[h,smul_smul]
  apply sum_congr rfl
  intro i _
  rw[mul_comm (X none none),mul_comm (X (some i) (some i))]

theorem wcDiag_ff (a b:Coeff m) (X:Op (Label m)):wcDiag a b X none none=
    ∑i:Fin m,(b i:ℂ)*(b i:ℂ)*X (some i) (some i):=by
  simp[wcDiag_apply,Matrix.sum_apply,matrixUnit_apply]
theorem wcDiag_if (a b:Coeff m) (X:Op (Label m)) (i:Fin m):wcDiag a b X (some i) none=0:=by
  simp[wcDiag_apply,Matrix.sum_apply,matrixUnit_apply]
theorem wcDiag_fi (a b:Coeff m) (X:Op (Label m)) (i:Fin m):wcDiag a b X none (some i)=0:=by
  simp[wcDiag_apply,Matrix.sum_apply,matrixUnit_apply]
theorem wcDiag_ij (a b:Coeff m) (X:Op (Label m)) (i j:Fin m):wcDiag a b X (some i) (some j)=
    if i=j then (a i:ℂ)*(a i:ℂ)*X none none else 0:=by
  by_cases h:i=j
  · subst j;simp[wcDiag_apply,Matrix.sum_apply,matrixUnit_apply,mul_ite,Finset.sum_ite_eq]
  · simp[wcDiag_apply,Matrix.sum_apply,matrixUnit_apply,mul_ite,h]
    apply sum_eq_zero
    intro l _
    by_cases hl:i=l
    · subst l;simp[h,Ne.symm h]
    · simp[hl]

theorem wcDiag_trace (a b:Coeff m) (X:Op (Label m)):(wcDiag a b X).trace=(wc a b X).trace:=by
  simp[Matrix.trace,Matrix.diag,Fintype.sum_option,wcDiag_ff,wc_ff,wcDiag_ij,wc_ij]

def diagAmp (l0:ℝ) (l:Coeff m):Label m→ℝ
  | none=>l0
  | some i=>l i
def filter (l0:ℝ) (l:Coeff m):Op (Label m):=diagonal (fun j=>(diagAmp l0 l j:ℂ))
def signedFilter (l0:ℝ) (l:Coeff m):Op (Label m):=diagonal (fun j=>zsign m j*(diagAmp l0 l j:ℂ))

theorem filter_apply (l0:ℝ) (l:Coeff m) (X:Op (Label m)) (i j:Label m):
    adMap (filter l0 l) X i j=(diagAmp l0 l i:ℂ)*X i j*(diagAmp l0 l j:ℂ):=by
  simp[adMap_apply,filter,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.diagonal_conjTranspose,Complex.star_def]
theorem signedFilter_apply (l0:ℝ) (l:Coeff m) (X:Op (Label m)) (i j:Label m):
    adMap (signedFilter l0 l) X i j=(zsign m i*(diagAmp l0 l i:ℂ))*X i j*
       (zsign m j*(diagAmp l0 l j:ℂ)):=by
  simp[adMap_apply,signedFilter,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.diagonal_conjTranspose,zsign,Complex.star_def,apply_ite conj]

def splitPlus (a b:Coeff m) (l0:ℝ) (l:Coeff m):QMap (Label m) (Label m):=
  wcDiag a b+(1/2:ℂ) • adMap (filter l0 l)
def splitMinus (l0:ℝ) (l:Coeff m):QMap (Label m) (Label m):=
  (1/2:ℂ) • adMap (signedFilter l0 l)

theorem half_ad_CP (K:Op (Label m)):CP ((1/2:ℂ) • adMap K):=by
  have h:((1/2:ℂ))=(((1/2:ℝ)):ℂ):=by norm_num
  rw[h];exact (adMap_CP _).smulReal (by norm_num)
theorem splitPlus_CP (a b:Coeff m) (l0:ℝ) (l:Coeff m):CP (splitPlus a b l0 l):=
  (wcDiag_CP _ _).add (half_ad_CP _)
theorem splitMinus_CP (l0:ℝ) (l:Coeff m):CP (splitMinus l0 l):=half_ad_CP _


#print axioms wcDiag_CP
#print axioms splitPlus_CP

end
end General
end PlatypusPPT
