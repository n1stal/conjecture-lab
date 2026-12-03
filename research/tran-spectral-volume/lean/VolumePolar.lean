module
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section
open Finset Matrix Complex
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
namespace AbsoluteVolume
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 1400000
variable {J:Type*}[Fintype J][DecidableEq J]

/-- Square complex matrices admit a unitary polar extension even when singular. -/
theorem exists_unitary_polar (B:Matrix J J ℂ):
    ∃ (U:unitary (Matrix J J ℂ)) (A:Matrix J J ℂ),
      A.PosSemidef ∧ B=(U:Matrix J J ℂ)*A :=by
  classical
  let P:=Bᴴ*B
  have hP:P.PosSemidef:=Matrix.posSemidef_conjTranspose_mul_self B
  let V0:=hP.isHermitian.eigenvectorUnitary
  let V:Matrix J J ℂ:=V0
  let l:=hP.isHermitian.eigenvalues
  let a:J→ℝ:=fun i=>Real.sqrt (l i)
  let W:=B*V
  have v1:Vᴴ*V=1:=V0.property.1
  have v2:V*Vᴴ=1:=V0.property.2
  have spec:P=V*diagonal (fun i=>(l i:ℂ))*Vᴴ:=by
    simpa [V0,V,l,Matrix.star_eq_conjTranspose,Unitary.conjStarAlgAut_apply,Function.comp_def] using hP.isHermitian.spectral_theorem
  have l0(i:J):0≤l i:=hP.eigenvalues_nonneg i
  have hW:Wᴴ*W=diagonal (fun i=>(l i:ℂ)):=by
    unfold W
    rw [conjTranspose_mul]
    calc
      _=Vᴴ*P*V:=by simp [P,Matrix.mul_assoc]
      _=(Vᴴ*V)*diagonal (fun i=>(l i:ℂ))*(Vᴴ*V):=by rw [spec];simp [Matrix.mul_assoc]
      _=_:=by rw [v1,Matrix.one_mul,Matrix.mul_one]
  have gram(i j:J):(∑ k:J,conj (W k i)*W k j)=if i=j then (l i:ℂ) else 0:=by
    simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.diagonal_apply,Complex.star_def]
      using congrArg (fun M:Matrix J J ℂ=>M i j) hW
  have wzero(i:J)(hi:¬0<l i):∀k:J,W k i=0:=by
    have lz:l i=0:=le_antisymm (le_of_not_gt hi) (l0 i)
    have e:=gram i i
    simp only [ite_eq_left, lz, Complex.ofReal_zero] at e
    have er:=congrArg Complex.re e
    simp only [Complex.re_sum,Complex.zero_re] at er
    have he:(∑ k:J,Complex.normSq (W k i))=0:=by
      convert er using 1
      apply sum_congr rfl;intro k _
      rw [mul_comm,Complex.mul_conj,Complex.ofReal_re]
    intro k
    exact Complex.normSq_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun _ _=>Complex.normSq_nonneg _).mp he k (mem_univ _))
  let s:Set J:={i|0<l i}
  let f:J→EuclideanSpace ℂ J:=fun i=>WithLp.toLp 2 (fun k=>W k i/(a i:ℂ))
  have orth:Orthonormal ℂ (s.domRestrict f):=by
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪f i.val,f j.val⟫_ℂ = if i=j then 1 else 0
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    change (∑ k:J,conj (W k i.val/(a i.val:ℂ))*(W k j.val/(a j.val:ℂ)))=_
    have ex:(∑ k:J,conj (W k i.val/(a i.val:ℂ))*(W k j.val/(a j.val:ℂ)))=
        (∑ k:J,conj (W k i.val)*W k j.val)/((a i.val:ℂ)*(a j.val:ℂ)):=by
      rw [sum_div]
      apply sum_congr rfl
      intro k _
      rw [map_div₀,Complex.conj_ofReal,div_mul_div_comm]
    rw [ex,gram]
    by_cases e:i=j
    · subst j
      simp only [ite_eq_left]
      have ai:0<a i.val:=Real.sqrt_pos_of_pos i.property
      have an:(a i.val:ℂ)≠0:=by exact_mod_cast ai.ne'
      have sq:((a i.val:ℂ))^2=(l i.val:ℂ):=by
        rw [←Complex.ofReal_pow,Real.sq_sqrt (l0 _)]
      rw [←pow_two,←sq,div_self (pow_ne_zero _ an)]
    · have ev:i.val≠j.val:=fun hj=>e (Subtype.ext hj)
      simp [e,ev]
  obtain ⟨L0,hL0⟩:=orth.exists_orthonormalBasis_extension_of_card_eq (finrank_euclideanSpace (𝕜:=ℂ) (ι:=J))
  let L:Matrix J J ℂ:=(EuclideanSpace.basisFun J ℂ).toBasis.toMatrix L0.toBasis
  have hLu:L∈unitary (Matrix J J ℂ):=(EuclideanSpace.basisFun J ℂ).toMatrix_orthonormalBasis_mem_unitary L0
  let Lunit:unitary (Matrix J J ℂ):=⟨L,hLu⟩
  have lc(k i:J):L k i= L0 i k:=rfl
  have hw:L*diagonal (fun i=>(a i:ℂ))=W:=by
    ext k i
    rw [Matrix.mul_diagonal]
    by_cases hi:0<l i
    · have eqi:=hL0 i hi
      have eqi':L k i=W k i/(a i:ℂ):=by rw [lc,eqi]
      rw [eqi']
      have an:(a i:ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos_of_pos hi).ne'
      field_simp
    · have wi:=wzero i hi k
      have ai:a i=0:=Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hi)
      simp [wi,ai]
  let U:unitary (Matrix J J ℂ):=Lunit*star V0
  let A:Matrix J J ℂ:=V*diagonal (fun i=>(a i:ℂ))*Vᴴ
  have dpsd:(diagonal (fun i=>(a i:ℂ)):Matrix J J ℂ).PosSemidef:=by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact Complex.nonneg_iff.mpr ⟨Real.sqrt_nonneg _,by simp⟩
  have apsd:A.PosSemidef:=dpsd.mul_mul_conjTranspose_same V
  refine ⟨U,A,apsd,?_⟩
  change B=(L*Vᴴ)*(V*diagonal (fun i=>(a i:ℂ))*Vᴴ)
  calc
    B=W*Vᴴ:=by simp [W,Matrix.mul_assoc,v2]
    _=L*diagonal (fun i=>(a i:ℂ))*Vᴴ:=by rw [hw]
    _=_:=by simp [Matrix.mul_assoc,←Matrix.mul_assoc Vᴴ V,v1]
#print axioms exists_unitary_polar
end
end AbsoluteVolume
