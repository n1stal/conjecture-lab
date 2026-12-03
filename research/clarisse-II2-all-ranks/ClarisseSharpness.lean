module
public import ClarisseComplete

@[expose] public section
open Finset Matrix Complex PPTBoundary QubitCollar SchmidtTwo SchmidtK
open scoped BigOperators ComplexConjugate ComplexOrder
namespace ClarisseK2
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1000000

variable {J:Type*}[Fintype J][DecidableEq J]

theorem diagonal_Cauchy (a b:J→ℂ):
    normSq (∑j,a j*b j)≤mass a*mass b:=by
  have hn:‖∑j,a j*b j‖≤∑j,‖a j‖*‖b j‖:=by
    simp_rw [←norm_mul]
    exact norm_sum_le _ _
  have hs:0≤∑j,‖a j‖*‖b j‖:=sum_nonneg fun _ _=>by positivity
  have hc:=Finset.sum_mul_sq_le_sq_mul_sq univ (fun j:J=>‖a j‖) (fun j:J=>‖b j‖)
  simp_rw [Complex.sq_norm] at hc
  rw [←Complex.sq_norm]
  unfold mass
  nlinarith only [hc,mul_nonneg (sub_nonneg.mpr hn) (add_nonneg (norm_nonneg (∑j,a j*b j)) hs)]

/-- The exact trace versus Hilbert-Schmidt rank inequality for a
vectorized finite square matrix. -/
theorem trace_rankK_bound (k:ℕ)(z:J×J→ℂ)(hz:rankK k z):
    normSq (∑j,z (j,j))≤(k:ℝ)*mass z:=by
  obtain ⟨a,b,he⟩:=hz
  obtain ⟨u,v,hu,hn,ho,_⟩:=orthogonal_prod_decomp k a b
  have zEq:z=∑i,prodVec (u i) (v i):=he.trans hu
  have zm:mass z=∑i,mass (v i):=by rw [zEq,mass_orthogonal_sum k u v hn ho]
  let f(i:Fin k):ℂ:=∑j:J,u i j*v i j
  have hf(i:Fin k):‖f i‖^2≤mass (v i):=by
    rw [Complex.sq_norm]
    have e:=diagonal_Cauchy (u i) (v i)
    have hu1:mass (u i)≤1:=by
      rcases hn i with hh|hh
      · have e:=congrArg Complex.re hh
        simpa [linf_mass] using e.le
      · simp [hh.1,mass]
    change normSq (∑j,u i j*v i j)≤mass (v i)
    exact e.trans (by simpa using mul_le_mul_of_nonneg_right hu1 (mass_nonneg _))
  have ztrace:(∑j,z (j,j))=∑i,f i:=by
    rw [zEq]
    simp only [Finset.sum_apply,prodVec,f]
    rw [sum_comm]
  rw [ztrace,←Complex.sq_norm]
  have hnorm:‖∑i,f i‖≤∑i,‖f i‖:=norm_sum_le _ _
  have hsum0:0≤∑i,‖f i‖:=sum_nonneg fun _ _=>norm_nonneg _
  have hc:=Finset.sum_mul_sq_le_sq_mul_sq univ (fun i:Fin k=>1:Fin k→ℝ) (fun i=>‖f i‖)
  have hcs:(∑i,‖f i‖)^2≤(k:ℝ)*∑i,‖f i‖^2:=by simpa using hc
  have hm:(∑i,‖f i‖^2)≤mass z:=by rw [zm];exact sum_le_sum fun i _=>hf i
  calc
    _≤(∑i,‖f i‖)^2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr hnorm) (add_nonneg (norm_nonneg (∑i,f i)) hsum0)]
    _≤(k:ℝ)*∑i,‖f i‖^2:=hcs
    _≤(k:ℝ)*mass z:=mul_le_mul_of_nonneg_left hm (by positivity)

def maxEntFour:Fin 4×Fin 4→ℂ:=diagVec (fun _=>1/2)
theorem maxEntFour_mass:mass maxEntFour=1:=by
  norm_num [maxEntFour,diagVec,mass,Fintype.sum_prod_type,Fin.sum_univ_four,Complex.normSq_apply]

theorem maxEntFour_overlap {z:Fin 4×Fin 4→ℂ}(hz:rankK 2 z):
    normSq (linf maxEntFour z)≤mass z/2:=by
  have e:linf maxEntFour z=(1/2:ℂ)*(∑j,z (j,j)):=by
    simp only [linf,dotProduct,Pi.star_apply,Complex.star_def,maxEntFour,diagVec,Fintype.sum_prod_type]
    rw [mul_sum]
    apply sum_congr rfl;intro i _
    rw [sum_eq_single i]
    · simp only [ite_eq_left rfl]
      change conj ((1/2:ℝ):ℂ)*z (i,i)=(1/2:ℂ)*z (i,i)
      rw [Complex.conj_ofReal,Complex.ofReal_div]
      norm_num
    · intro j _ hj;simp [Ne.symm hj]
    · simp
  rw [e,Complex.normSq_mul]
  have h:=trace_rankK_bound 2 z hz
  norm_num [Complex.normSq_apply] at h ⊢
  nlinarith only [h]

def sharpW:Mat (Fin 4) (Fin 4):=1-(2:ℝ) •dyad maxEntFour maxEntFour
theorem sharpW_form (z:Fin 4×Fin 4→ℂ):
    (ses sharpW z z).re=mass z-2*normSq (linf maxEntFour z):=by
  unfold sharpW ses
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub]
  change (linf z z - star z ⬝ᵥ (((2:ℝ) •dyad maxEntFour maxEntFour)*ᵥz)).re=_
  rw [Matrix.smul_mulVec,dotProduct_smul]
  change (linf z z-(2:ℂ)*ses (dyad maxEntFour maxEntFour) z z).re=_
  rw [linf_mass,ses_dyad]
  rw [mul_comm (conj (linf maxEntFour z)),Complex.mul_conj]
  simp [Complex.mul_re]
theorem sharpW_nonneg {z:Fin 4×Fin 4→ℂ}(hz:rankK 2 z):0≤(ses sharpW z z).re:=by
  rw [sharpW_form]
  linarith [maxEntFour_overlap hz]
theorem sharpW_trace:sharpW.trace.re=14:=by
  unfold sharpW
  rw [Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,trace_dyad,linf_mass,maxEntFour_mass]
  norm_num
theorem sharpW_self:(ses sharpW maxEntFour maxEntFour).re= -1:=by
  rw [sharpW_form,maxEntFour_mass,linf_mass,maxEntFour_mass]
  norm_num

/-- Sharpness as an explicit finite physical density state. Every
beta strictly greater than 14 fails on the four-level maximally
entangled state. -/
theorem sharp_fourteen (beta:ℝ)(hb:14<beta):
    ¬schmidtK 2 ((1:Mat (Fin 4) (Fin 4))+beta •dyad maxEntFour maxEntFour):=by
  intro h
  have bad:(sharpW*((1:Mat (Fin 4) (Fin 4))+beta •dyad maxEntFour maxEntFour)).trace.re<0:=by
    rw [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,Matrix.trace_add,Matrix.trace_smul,
      Complex.add_re,Complex.smul_re,sharpW_trace,trace_mul_d,sharpW_self]
    simp only [smul_eq_mul]
    linarith
  obtain ⟨N,w,z,hw,hz,hsum⟩:=h
  rw [hsum,Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum] at bad
  simp only [Matrix.mul_smul,Matrix.trace_smul,Complex.smul_re,trace_mul_d] at bad
  exact (not_lt_of_ge (sum_nonneg fun i _=>mul_nonneg (hw i) (sharpW_nonneg (hz i)))) bad

/-- The exact upper endpoint is sharp, witnessed by a genuine
trace-one positive operator in fixed physical dimensions. -/
theorem clarisse_sharpness:
    ∃rho:Mat (Fin 4) (Fin 4),rho.PosSemidef∧rho.trace=1∧
      ∀beta:ℝ,14<beta→¬schmidtK 2 ((1:Mat (Fin 4) (Fin 4))+beta •rho):=by
  refine ⟨dyad maxEntFour maxEntFour,Matrix.posSemidef_vecMulVec_self_star _,?_,sharp_fourteen⟩
  rw [trace_dyad,linf_mass,maxEntFour_mass,Complex.ofReal_one]

#print axioms clarisse_sharpness
#print axioms trace_rankK_bound
#print axioms maxEntFour_overlap
#print axioms sharp_fourteen
end
end ClarisseK2

