module
public import VolumeUnitary
@[expose] public section
open Finset Matrix Complex
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace MatrixOrder Matrix.Norms.L2Operator
namespace AbsoluteVolume
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 1200000
variable {J K L:Type*}[Fintype J][Fintype K][Fintype L][DecidableEq J][DecidableEq K][DecidableEq L]

/-- Real nuclear norm for a Hermitian operator, as the sum of real absolute eigenvalues. -/
def traceNormHerm (W:Matrix J J ℂ)(hh:W.IsHermitian):ℝ:=∑i,|hh.eigenvalues i|

/-- Sign is chosen unitary even on the kernel. -/
theorem sign_exists(W:Matrix J J ℂ)(hh:W.IsHermitian):
    ∃S:unitary (Matrix J J ℂ), (S:Matrix J J ℂ).IsHermitian ∧
      ((S:Matrix J J ℂ)*W).PosSemidef ∧
      ((S:Matrix J J ℂ)*W).trace.re=traceNormHerm W hh ∧
      ‖(S:Matrix J J ℂ)*W‖=‖W‖ :=by
  classical
  let U0:=hh.eigenvectorUnitary
  let U:Matrix J J ℂ:=U0
  let l:=hh.eigenvalues
  let s:J→ℂ:=fun i=>if 0≤l i then 1 else -1
  have us:(diagonal s:Matrix J J ℂ)∈unitary (Matrix J J ℂ):=by
    constructor <;> simp only [Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal] <;> ext i j <;> by_cases e:i=j
    all_goals first | subst j; by_cases h:0≤l i <;> simp [Matrix.diagonal_apply,Matrix.one_apply,s,h,Complex.star_def] | simp [Matrix.diagonal_apply,Matrix.one_apply,e]
  let Sd:unitary (Matrix J J ℂ):=⟨diagonal s,us⟩
  let S:unitary (Matrix J J ℂ):=U0*Sd*star U0
  have u1:Uᴴ*U=1:=U0.property.1
  have u2:U*Uᴴ=1:=U0.property.2
  have spec:W=U*diagonal (fun i=>(l i:ℂ))*Uᴴ:=by
    simpa [U0,U,l,Matrix.star_eq_conjTranspose,Unitary.conjStarAlgAut_apply,Function.comp_def] using hh.spectral_theorem
  have sdherm:(diagonal s:Matrix J J ℂ).IsHermitian:=by
    rw [Matrix.IsHermitian,Matrix.diagonal_conjTranspose]
    congr 1;funext i;by_cases hi:0≤l i <;> simp [s,hi,Complex.star_def]
  have sh:(S:Matrix J J ℂ).IsHermitian:=by
    change (U*diagonal s*Uᴴ).IsHermitian
    unfold Matrix.IsHermitian
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,sdherm.eq,Matrix.mul_assoc]
  have diagprod:(diagonal s:Matrix J J ℂ)*diagonal (fun i=>(l i:ℂ))=diagonal (fun i=>((|l i|:ℝ):ℂ)):=by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1;funext i
    by_cases h:0≤l i
    · simp [s,h,abs_of_nonneg h]
    · simp [s,h,abs_of_nonpos (le_of_not_ge h)]
  have sw:(S:Matrix J J ℂ)*W=U*diagonal (fun i=>((|l i|:ℝ):ℂ))*Uᴴ:=by
    change (U*diagonal s*Uᴴ)*W=_
    rw [spec]
    simp only [Matrix.mul_assoc]
    rw [←Matrix.mul_assoc Uᴴ U,u1,Matrix.one_mul,←Matrix.mul_assoc (diagonal s),diagprod]
  have psd:(diagonal (fun i=>((|l i|:ℝ):ℂ)):Matrix J J ℂ).PosSemidef:=by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact Complex.nonneg_iff.mpr ⟨abs_nonneg _,by simp⟩
  refine ⟨S,sh,sw ▸ psd.mul_mul_conjTranspose_same U,?_,?_⟩
  · rw [sw,Matrix.trace_mul_cycle,u1,Matrix.one_mul,Matrix.trace_diagonal]
    simp [traceNormHerm,l]
  · exact CStarRing.norm_coe_unitary_mul S W

theorem psd_sqrt_exists(A:Matrix J J ℂ)(hA:A.PosSemidef):
    ∃R:Matrix J J ℂ,R.PosSemidef ∧ R*R=A:=by
  refine ⟨CFC.sqrt A,(CFC.sqrt_nonneg A).posSemidef,?_⟩
  rw [←sq]
  exact CFC.sq_sqrt A

theorem traceReal_nonneg {A:Matrix J J ℂ}(hA:A.PosSemidef):0≤A.trace.re:=
  (Complex.nonneg_iff.mp hA.trace_nonneg).1

theorem psd_norm_le_trace {A:Matrix J J ℂ}(hA:A.PosSemidef):‖A‖≤A.trace.re:=by
  let U:=hA.isHermitian.eigenvectorUnitary
  let l:=hA.isHermitian.eigenvalues
  have spec:A=(U:Matrix J J ℂ)*diagonal (fun i=>(l i:ℂ))*(star U:unitary (Matrix J J ℂ)):=by
    simpa [U,l,Unitary.conjStarAlgAut_apply,Function.comp_def] using hA.isHermitian.spectral_theorem
  have ht:A.trace.re=∑i,l i:=by simp [l,hA.isHermitian.trace_eq_sum_eigenvalues]
  rw [spec,CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul,Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by rw [←spec];exact traceReal_nonneg hA)).mpr
  intro i
  rw [Complex.norm_real,Real.norm_of_nonneg (hA.eigenvalues_nonneg i),←spec,ht]
  exact single_le_sum (fun j _=>hA.eigenvalues_nonneg j) (mem_univ _)

theorem norm_gram_le(M:Matrix J K ℂ):‖M‖≤Real.sqrt ((Mᴴ*M).trace.re):=by
  have h:=psd_norm_le_trace (Matrix.posSemidef_conjTranspose_mul_self M)
  rw [Matrix.l2_opNorm_conjTranspose_mul_self,←pow_two] at h
  exact (Real.le_sqrt (norm_nonneg _) (traceReal_nonneg (Matrix.posSemidef_conjTranspose_mul_self M))).2 h

theorem traceReal_mono {A B:Matrix J J ℂ}(h:A≤B):A.trace.re≤B.trace.re:=by
  have hp:(B-A).PosSemidef:=(sub_nonneg.mpr h).posSemidef
  have htr:=traceReal_nonneg hp
  rw [Matrix.trace_sub,Complex.sub_re] at htr
  linarith

theorem psd_entry_le {A:Matrix J J ℂ}(hA:A.PosSemidef)(i j:J):
    ‖A i j‖ ≤ Real.sqrt ((A i i).re)*Real.sqrt ((A j j).re):=by
  obtain ⟨R,hR,hRR⟩:=psd_sqrt_exists A hA
  let v(k:J):EuclideanSpace ℂ J:=WithLp.toLp 2 (fun l=>R l k)
  have e(k l:J): ⟪v k,v l⟫_ℂ=A k l:=by
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
    change (∑a,conj (R a k)*R a l)=A k l
    have rg:Rᴴ*R=A:=by rw [hR.isHermitian.eq,hRR]
    have he:=congrArg (fun M:Matrix J J ℂ=>M k l) rg
    simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def] using he
  have vn(k:J): ‖v k‖=Real.sqrt ((A k k).re):=by
    have ee:=norm_sq_eq_re_inner (𝕜:=ℂ) (v k)
    change ‖v k‖^2=(⟪v k,v k⟫_ℂ).re at ee
    rw [e] at ee
    rw [←ee,Real.sqrt_sq (norm_nonneg _)]
  calc
    ‖A i j‖=‖⟪v i,v j⟫_ℂ‖:=by rw [e]
    _≤‖v i‖*‖v j‖:=norm_inner_le_norm (v i) (v j)
    _=_:=by rw [vn,vn]

#print axioms sign_exists
#print axioms psd_entry_le
#print axioms norm_gram_le
end
end AbsoluteVolume
