module
public import PhysicalClipGeometry
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section
open Finset Matrix Complex PPTBoundary SchmidtTwo QubitCollar Polynomial
open scoped BigOperators ComplexConjugate ComplexOrder Polynomial
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
variable {K J I A B:Type*}[Fintype K][Fintype J][Fintype I][Fintype A][Fintype B]
  [DecidableEq K][DecidableEq J][DecidableEq I][DecidableEq A][DecidableEq B]

/-- The product-ray Gram determinant transfers even for noncommuting
separable B. The actual PSD principal minors are precisely those in
the sealed v2 frame argument; no additional physical assumption. -/
theorem noncommuting_frame_coeff {k:ℕ}(H C:Mat A B)(hh:H.IsHermitian)(hb:kBP k H)
    (hs:Separable C)(j:ℕ)(hj:j≤k):
    0≤((detPoly (H*C)).coeff j).re:=by
  obtain ⟨N,a,b,hB⟩:=sep_frame_eq C hs
  let V:Matrix (A×B) (Fin N) ℂ:=Matrix.of (fun p i=>prodVec (a i) (b i) p)
  change C=V*Vᴴ at hB
  let G:Matrix (Fin N) (Fin N) ℂ:=Matrix.of (fun u v=>ses H (prodVec (a u) (b u)) (prodVec (a v) (b v)))
  have eq:G=Vᴴ*H*V:=by
    ext i j
    rw [Matrix.mul_assoc]
    simp [G,ses,Matrix.mul_apply,Matrix.mulVec,dotProduct,conjTranspose_apply,V]
  have ep:detPoly G=detPoly (H*C):=by rw [eq,Matrix.mul_assoc,detPoly_ab,Matrix.mul_assoc,←hB]
  have q:=frame_det_nonnegative H hh hb a b hj
  change 0≤((detPoly G).coeff j).re at q
  rwa [ep] at q

theorem detPoly_unitary_similarity(U:unitary (Matrix K K ℂ))(X:Matrix K K ℂ):
    detPoly ((U:Matrix K K ℂ)*X*(U:Matrix K K ℂ)ᴴ)=detPoly X:=by
  let M:Matrix K K ℂ:=U
  change detPoly (M*X*Mᴴ)=_
  rw [Matrix.mul_assoc,detPoly_ab,Matrix.mul_assoc,show Mᴴ*M=1 from U.property.1,Matrix.mul_one]

theorem detPoly_reindex_exact (e:K≃J)(M:Matrix K K ℂ):
    detPoly (Matrix.reindex e e M)=detPoly M:=by
  unfold detPoly
  have h:(1+(X:ℂ[X]) •(Matrix.reindex e e M).map Polynomial.C)=
    Matrix.reindex e e (1+(X:ℂ[X]) •M.map Polynomial.C):=by
    ext i j
    by_cases hij:i=j
    · subst j
      simp [Matrix.reindex_apply,Matrix.one_apply,Matrix.map_apply]
    · have hn:e.symm i≠e.symm j:=fun ee=>hij (e.symm.injective ee)
      simp [Matrix.reindex_apply,Matrix.one_apply,Matrix.map_apply,hij,hn]
  rw [h,Matrix.det_reindex_self]

theorem detPoly_blocks(A:Matrix I I ℂ)(B:Matrix J J ℂ):
    detPoly (Matrix.fromBlocks A 0 0 B)=detPoly A*detPoly B:=by
  unfold detPoly
  have h:(1+(X:ℂ[X]) •(Matrix.fromBlocks A 0 0 B).map Polynomial.C)=
      Matrix.fromBlocks (1+(X:ℂ[X]) •A.map Polynomial.C) 0 0
       (1+(X:ℂ[X]) •B.map Polynomial.C):=by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp [Matrix.one_apply,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.map_apply]
  rw [h,Matrix.det_fromBlocks_zero₂₁]

theorem detPoly_diagonal_real(f:K→ℝ):
    detPoly (diagonal (fun i=>(f i:ℂ)))=(epoly univ f).map Complex.ofRealHom:=by
  let U:unitary (Matrix K K ℂ):=1
  have eq:specM U f=diagonal (fun i=>(f i:ℂ)):=by
    unfold specM U
    simp
  rw [←eq,detPoly_spectral]

/-- Compressing the W block by a unit hole makes one exact zero in its
real eigenvalue list. The determinant polynomial remains that of the
non-Hermitian product D P; this is the needed noncommuting bridge. -/
theorem detPoly_hole_block(l:K→ℝ)(w:K→ℂ)(hw:mass w=1):
    ∃ν:K→ℝ,detPoly (diagonal (fun i=>(l i:ℂ))*holeProj w)=
      (epoly univ ν).map Complex.ofRealHom∧∃i,ν i=0:=by
  let P:=holeProj w
  let D:=diagonal (fun i=>(l i:ℂ))
  let E:=P*D*P
  have hP:P.IsHermitian:=holeProj_hermitian w
  have p2:P*P=P:=holeProj_idem w hw
  have hD:D.IsHermitian:=by
    ext i j
    by_cases h:i=j
    · subst j;simp [D,Matrix.conjTranspose_apply]
    · simp [D,Matrix.conjTranspose_apply,Matrix.diagonal_apply,h,Ne.symm h]
  have hE:E.IsHermitian:=compression_hermitian P D hP hD
  have de:detPoly E=detPoly (D*P):=by
    unfold E
    rw [Matrix.mul_assoc,detPoly_ab,Matrix.mul_assoc,p2]
  let ν:=hE.eigenvalues
  have eq:E=specM hE.eigenvectorUnitary ν:=canonical_spec E hE
  have e1:detPoly E=(epoly univ ν).map Complex.ofRealHom:=by rw [eq,detPoly_spectral]
  refine ⟨ν,de.symm.trans e1,?_⟩
  have pw:P*ᵥw=0:=by
    unfold P holeProj
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,dyad_mulVec_eq,linf_mass,hw,Complex.ofReal_one,one_smul,sub_self]
  have ew:E*ᵥw=0:=by
    unfold E
    rw [←Matrix.mulVec_mulVec,pw,Matrix.mulVec_zero]
  have wne:w≠0:=by intro e;rw [e] at hw;simp [mass] at hw
  have een:¬IsUnit E:=by
    intro h
    apply wne
    apply Matrix.mulVec_injective_iff_isUnit.mpr h
    rw [ew,Matrix.mulVec_zero]
  have det0:E.det=0:=by
    by_contra! hn
    exact een (E.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hn))
  have detE:E.det=∏i,(ν i:ℂ):=by rw [eq,specM_det]
  rw [detE] at det0
  by_contra! hn
  have no:∏i,(ν i:ℂ)≠0:=prod_ne_zero_iff.mpr (fun i _=>by exact_mod_cast hn i)
  exact no det0

end
end SchmidtCollar
#print axioms SchmidtCollar.noncommuting_frame_coeff
#print axioms SchmidtCollar.detPoly_hole_block
