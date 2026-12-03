module
public import ChartSpan

@[expose] public section
open Matrix Finset Complex Filter
open scoped Topology ComplexOrder ComplexConjugate BigOperators
namespace PPTBoundary
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {K : Type*} [Fintype K] [DecidableEq K]

theorem dyad_mulVec_eq (p q x:K→ℂ) : dyad p q *ᵥx=linf q x • p := by
  funext i; simp only [dyad_apply,mulVec,dotProduct,linf,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  apply sum_congr rfl; intro j _;change p i*conj (q j)*x j=conj (q j)*x j*p i;ring
theorem dyad_self_hermitian (q:K→ℂ) : (dyad q q).IsHermitian := by
  ext i j; simp [conjTranspose_apply,mul_comm]
def rayHole (q:K→ℂ):Matrix K K ℂ := 1-dyad q q
theorem hole_hermitian (q:K→ℂ) : (rayHole q).IsHermitian := Matrix.isHermitian_one.sub (dyad_self_hermitian q)
theorem hole_mulVec (q x:K→ℂ) : rayHole q *ᵥx=x-linf q x • q := by simp [rayHole,sub_mulVec,dyad_mulVec_eq]
theorem hole_null {q:K→ℂ} (h:linf q q=1) : rayHole q*ᵥq=0 := by simp [hole_mulVec,h]
theorem hole_fix {q x:K→ℂ} (h:linf q x=0) : rayHole q*ᵥx=x := by simp [hole_mulVec,h]
theorem hole_kill_matrix {q:K→ℂ} {Y:Matrix K K ℂ} (hy:Y.IsHermitian) (hn:Y*ᵥq=0) :
    rayHole q * Y=Y ∧ Y*rayHole q=Y := by
  have hr : Y*rayHole q=Y := by simp [rayHole,mul_sub,dyad,Matrix.mul_vecMulVec,hn]
  have hl:=congrArg Matrix.conjTranspose hr
  simpa [(hole_hermitian q).eq,hy.eq] using And.intro hl hr

theorem mulVec_cont_pair : Continuous (fun t : (Matrix K K ℂ) × (K→ℂ) => t.1 *ᵥ t.2) := by
  change Continuous (fun t : (Matrix K K ℂ) × (K→ℂ) => fun i=>∑j,t.1 i j*t.2 j);fun_prop
theorem ses_cont_triple : Continuous (fun t : Matrix K K ℂ × ((K→ℂ) × (K→ℂ)) =>
  ses t.1 t.2.1 t.2.2) := by
  simp only [ses,Matrix.mulVec,dotProduct,Pi.star_apply,Complex.star_def];fun_prop
theorem linf_cont_pair : Continuous (fun t : (K→ℂ)×(K→ℂ)=>linf t.1 t.2) := by
  simp only [linf,dotProduct,Pi.star_apply,Complex.star_def];fun_prop

theorem eigenFloor [Nonempty K] {X:Matrix K K ℂ} (hx:X.PosSemidef) (q:K→ℂ) (hq:linf q q=1) :
    ∃ (r:ℝ) (v:K→ℂ), 0≤r ∧ r≤(ses X q q).re ∧ linf v v=1 ∧
      (X-r • (1:Matrix K K ℂ))*ᵥv=0 := by
  let hh:=hx.isHermitian
  obtain ⟨j,-,hmin⟩:=Finset.exists_min_image Finset.univ hh.eigenvalues (Finset.univ_nonempty)
  let e:=hh.eigenvalues
  let r:=e j
  let U:=hh.eigenvectorUnitary
  let M:Matrix K K ℂ:=U
  let v:K→ℂ:=fun i=>M i j
  have hu:Mᴴ*M=1:=U.property.1
  have hv:M*Mᴴ=1:=U.property.2
  have dv : linf v v=1 := by
    have h:=congrFun (congrFun hu j) j
    simpa [linf,v,Matrix.mul_apply,Matrix.conjTranspose_apply,dotProduct] using h
  have ev:X*ᵥv=r • v:=hh.mulVec_eigenvectorBasis j
  have de : X=M*diagonal (fun i=>(e i:ℂ))*Mᴴ := by
    simpa [M,U,e,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,Function.comp_def] using hh.spectral_theorem
  let d : K→ℂ := fun i=>((e i-r:ℝ):ℂ)
  have dpos:(diagonal d).PosSemidef := by
    apply PosSemidef.diagonal;intro i
    change (0:ℂ)≤((e i-r:ℝ):ℂ)
    exact_mod_cast sub_nonneg.mpr (hmin i (mem_univ _))
  have dp : (M*diagonal d*Mᴴ).PosSemidef:=dpos.mul_mul_conjTranspose_same M
  have dr : diagonal d=diagonal (fun i=>(e i:ℂ))-r • (1:Matrix K K ℂ) := by
    ext i k; by_cases h:i=k <;> simp [d,diagonal_apply,Matrix.one_apply,h]
  have yps:(X-r • (1:Matrix K K ℂ)).PosSemidef := by
    rw [dr,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,hv,←de] at dp
    exact dp
  have bound:=yps.re_dotProduct_nonneg q
  have form : ses (X-r • (1:Matrix K K ℂ)) q q=ses X q q-(r:ℂ) := by
    simp only [ses,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul]
    change _-r • linf q q=_; simp [hq,Complex.real_smul]
  refine ⟨r,v,hx.eigenvalues_nonneg j,?_,dv,?_⟩
  · change 0≤(ses (X-r • (1:Matrix K K ℂ)) q q).re at bound
    rw [form] at bound; simpa using bound
  · simp [sub_mulVec,smul_mulVec,ev]

theorem unit_sup_le {x:K→ℂ} (hu:linf x x=1) : ‖x‖≤1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro i
  have hh:=congrArg Complex.re hu
  have hs : (∑j,‖x j‖^2)=1 := by
    simpa [linf,dotProduct,Pi.star_apply,Complex.star_def,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re] using hh
  have hi:‖x i‖^2≤1 := hs ▸ single_le_sum (s:=univ) (fun j _=>sq_nonneg ‖x j‖) (mem_univ i)
  nlinarith [norm_nonneg (x i)]
end
end PPTBoundary
