module
public import SNkRank
public import SNkGammaAlgebra
public import SN2SpectralBridge
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section
open Matrix Finset Complex PPTBoundary QubitCollar Polynomial
open scoped ComplexOrder ComplexConjugate BigOperators Polynomial
namespace SchmidtTwo
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
variable {A B K I:Type*}[Fintype A][Fintype B][DecidableEq A][DecidableEq B]
  [Fintype K][DecidableEq K][Fintype I][DecidableEq I]

/-- Positivity on all actual bipartite sums of at most k product vectors. -/
def kBP(k:ℕ)(H:Matrix (A×B) (A×B) ℂ):Prop:=
  ∀z:A×B→ℂ,rankK k z→0≤(ses H z z).re

theorem kBP_two {k:ℕ}{H:Matrix (A×B) (A×B) ℂ}(hk:2≤k)(h:kBP k H):twoBP H:=
  fun z hz=>h z (rankTwo_rankK hk hz)

theorem kBP_scale {k:ℕ}(H:Matrix (A×B) (A×B) ℂ)(hb:kBP k H)(c:ℝ)(hc:0≤c):
    kBP k (c • H):=by
  intro z hz
  have h:=hb z hz
  change 0≤(star z ⬝ᵥ((c •H)*ᵥz)).re
  rw [Matrix.smul_mulVec,dotProduct_smul,Complex.smul_re]
  exact mul_nonneg hc h

/-- Compression to a span of at most k product rays is PSD. -/
theorem frame_psd {k:ℕ}(H:Matrix (A×B) (A×B) ℂ)(hh:H.IsHermitian)(hb:kBP k H)
    (a:I→A→ℂ)(b:I→B→ℂ)(hk:Fintype.card I≤k):
    (Matrix.of (fun i j=>ses H (prodVec (a i) (b i)) (prodVec (a j) (b j)))).PosSemidef:=by
  let V:Matrix (A×B) I ℂ:=Matrix.of (fun p i=>prodVec (a i) (b i) p)
  let G:Matrix I I ℂ:=Vᴴ*H*V
  have eq (i j:I):G i j=ses H (prodVec (a i) (b i)) (prodVec (a j) (b j)):=by
    show (Vᴴ*H*V) i j=_
    rw [Matrix.mul_assoc]
    simp [ses,Matrix.mul_apply,Matrix.mulVec,dotProduct,conjTranspose_apply,V]
  have gh:G.IsHermitian:=by
    unfold G
    rw [Matrix.IsHermitian,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hh.eq,Matrix.mul_assoc]
  have gp:G.PosSemidef:=Matrix.PosSemidef.of_dotProduct_mulVec_nonneg gh (fun z=>by
    change 0≤ses G z z
    rw [Complex.nonneg_iff]
    refine ⟨?_,(ses_diag_im gh z).symm⟩
    have e:ses G z z=ses H (V*ᵥz) (V*ᵥz):=by
      unfold G ses
      rw [Matrix.mul_assoc,←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,←Matrix.star_mulVec,←Matrix.mulVec_mulVec]
    rw [e]
    have e2:V*ᵥz=∑i,prodVec (z i •a i) (b i):=by
      ext p
      simp only [V,Matrix.of_apply,Matrix.mulVec,dotProduct,Finset.sum_apply,prodVec,Pi.smul_apply,smul_eq_mul]
      apply sum_congr rfl;intro i _
      ring
    rw [e2]
    exact hb _ (rankK_fintype k hk _ _))
  have e:G=Matrix.of (fun i j=>ses H (prodVec (a i) (b i)) (prodVec (a j) (b j))):=by ext i j;exact eq i j
  exact e ▸ gp

/-- A product frame with arbitrary nonnegative weights, absorbed into one
local vector by its square root. -/
theorem sep_frame_eq (C:Matrix (A×B) (A×B) ℂ)(hc:Separable C):
    ∃N:ℕ,∃a:Fin N→A→ℂ,∃b:Fin N→B→ℂ,
      C=(Matrix.of (fun p i=>prodVec (a i) (b i) p))*
        (Matrix.of (fun p i=>prodVec (a i) (b i) p))ᴴ:=by
  obtain ⟨N,w,x,y,hw,hC⟩:=hc
  refine ⟨N,fun i=>(Real.sqrt (w i):ℂ) •x i,y,?_⟩
  rw [hC]
  ext p q
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,Matrix.sum_apply,Finset.sum_apply,
    Pi.smul_apply,Matrix.smul_apply,prodRay,prodKet,vecMulVec_apply,Pi.star_apply,prodVec,Complex.real_smul,smul_eq_mul,Complex.star_def,
    map_mul,Complex.conj_ofReal]
  apply Finset.sum_congr rfl
  intro i _
  have e:(Real.sqrt (w i):ℂ)^2=(w i:ℂ):=by
    rw [←Complex.ofReal_pow,Real.sq_sqrt (hw i)]
  linear_combination -((x i p.1)*(y i p.2)*conj (x i q.1)*conj (y i q.2))*e

/-- The principal-minor determinant polynomial of the actual compression. -/
def detPoly (M:Matrix K K ℂ):ℂ[X]:=(1+(X:ℂ[X]) •M.map Polynomial.C).det

theorem frame_det_nonnegative {k:ℕ}(H:Matrix (A×B) (A×B) ℂ)(hh:H.IsHermitian)(hb:kBP k H)
    (a:I→A→ℂ)(b:I→B→ℂ) {j:ℕ}(hj:j≤k):
    0≤((detPoly (Matrix.of (fun u v=>ses H (prodVec (a u) (b u)) (prodVec (a v) (b v))))).coeff j).re:=by
  rw [detPoly,Matrix.coeff_det_one_add_X_smul_eq_sum_minors,Complex.re_sum]
  apply Finset.sum_nonneg
  intro s hs
  have card:Fintype.card s=j:=by rw [Fintype.card_coe];exact (Finset.mem_powersetCard.mp hs).2
  have ps:=frame_psd (I:=s) H hh hb (a ∘ Subtype.val) (b ∘ Subtype.val) (card.trans_le hj)
  exact (Complex.nonneg_iff.mp ps.det_nonneg).1

theorem mapC_mul {J:Type*}[Fintype J][DecidableEq J]
    (M:Matrix K I ℂ)(N:Matrix I J ℂ):
    (M*N).map Polynomial.C=M.map Polynomial.C*N.map Polynomial.C:=by
  apply Matrix.ext
  intro i j
  exact RingHom.map_matrix_mul M N i j Polynomial.C

theorem mapC_one:(1:Matrix K K ℂ).map Polynomial.C=1:=by
  ext i j
  by_cases h:i=j <;> simp [Matrix.one_apply,h]

theorem detPoly_ab (M:Matrix K I ℂ)(N:Matrix I K ℂ):
    detPoly (M*N)=detPoly (N*M):=by
  unfold detPoly
  rw [mapC_mul,mapC_mul]
  simpa only [Matrix.smul_mul,Matrix.mul_smul] using
    Matrix.det_one_add_mul_comm ((X:ℂ[X]) •M.map Polynomial.C) (N.map Polynomial.C)

theorem detPoly_spectral (U:unitary (Matrix K K ℂ))(f:K→ℝ):
    detPoly (specM U f)=(epoly univ f).map Complex.ofRealHom:=by
  let M:Matrix K K ℂ:=U
  let D:Matrix K K ℂ:=diagonal (fun i=>(f i:ℂ))
  have u1:Mᴴ*M=1:=U.property.1
  change detPoly (M*D*Mᴴ)=_
  rw [Matrix.mul_assoc,detPoly_ab,Matrix.mul_assoc,u1,Matrix.mul_one]
  unfold detPoly
  have eq:1+(X:ℂ[X]) •D.map Polynomial.C=diagonal (fun i=>1+Polynomial.C (f i:ℂ)*X):=by
    apply Matrix.ext
    intro i j
    by_cases h:i=j
    · subst j
      simp only [Matrix.add_apply,Matrix.one_apply_eq,Matrix.smul_apply,Matrix.map_apply,D,Matrix.diagonal_apply_eq,smul_eq_mul]
      rw [mul_comm (X:ℂ[X])]
    · simp only [Matrix.add_apply,Matrix.one_apply_ne h,Matrix.smul_apply,Matrix.map_apply,D,Matrix.diagonal_apply_ne _ h,map_zero,smul_zero,zero_add]
  rw [eq,Matrix.det_diagonal]
  unfold epoly
  simp [Polynomial.map_prod,Polynomial.map_add,Polynomial.map_mul,Complex.ofRealHom]

/-- Actual product-ray frame minors transfer to the eigenvalues whenever
H and a separable C are simultaneously diagonal in one unitary basis. -/
theorem gamma_product_frame {k:ℕ}(U:unitary (Matrix (A×B) (A×B) ℂ))(l f:A×B→ℝ)
    (hb:kBP k (specM U l))(hc:Separable (specM U f)):
    gamma k univ (fun i=>l i*f i):=by
  let H:=specM U l
  let C:=specM U f
  have hh:H.IsHermitian:=specM_herm _ _
  obtain ⟨N,a,b,hC⟩:=sep_frame_eq C hc
  let V:Matrix (A×B) (Fin N) ℂ:=Matrix.of (fun p i=>prodVec (a i) (b i) p)
  change C=V*Vᴴ at hC
  let G:Matrix (Fin N) (Fin N) ℂ:=Matrix.of (fun u v=>ses H (prodVec (a u) (b u)) (prodVec (a v) (b v)))
  have eq:G=Vᴴ*H*V:=by
    ext i j
    rw [Matrix.mul_assoc]
    simp [G,ses,Matrix.mul_apply,Matrix.mulVec,dotProduct,conjTranspose_apply,V]
  have ep:detPoly G=detPoly (H*C):=by
    rw [eq,Matrix.mul_assoc,detPoly_ab,Matrix.mul_assoc,←hC]
  have sp:H*C=specM U (fun i=>l i*f i):=specM_mul _ _ _
  intro j hj
  have q:=frame_det_nonnegative H hh hb a b hj
  change 0≤((detPoly G).coeff j).re at q
  rw [ep,sp,detPoly_spectral,Polynomial.coeff_map,epoly_coeff] at q
  simpa using q

/-- Every radius-one spectral perturbation is physically separable by the
prior Gurvits--Barnum theorem, giving the full gamma condition. -/
theorem witness_gamma_condition {k:ℕ}(H:Matrix (A×B) (A×B) ℂ)(hh:H.IsHermitian)(hb:kBP k H)
    (ht:H.trace.re=1):
    (∑i,hh.eigenvalues i)=1 ∧
      ∀f:A×B→ℝ,(∑i,(f i-1)^2)≤1→gamma k univ (fun i=>hh.eigenvalues i*f i):=by
  let U:=hh.eigenvectorUnitary
  let l:=hh.eigenvalues
  have spec:H=specM U l:=by
    simpa [specM,U,l,Matrix.star_eq_conjTranspose,Unitary.conjStarAlgAut_apply,Function.comp_def] using hh.spectral_theorem
  have tr:(∑i,l i)=1:=by rw [←specM_trace U l,←spec,ht]
  refine ⟨tr,?_⟩
  intro f hf
  have bs:Separable (specM U f):=arbitrary_unit_ball (specM_herm _ _) (by rwa [specM_dev])
  exact gamma_product_frame U l f (spec ▸ hb) bs
#print axioms gamma_product_frame
#print axioms witness_gamma_condition
end
end SchmidtTwo

