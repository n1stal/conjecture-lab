module
public import NoncommutingFrameDet
public import SpectralSubspaceCoordinates

@[expose] public section
open Finset Matrix Complex PPTBoundary SchmidtTwo QubitCollar Polynomial
open scoped BigOperators ComplexConjugate ComplexOrder Polynomial Matrix.Norms.Frobenius
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1300000
variable {K:Type*}[Fintype K][DecidableEq K]

/-- Exact block determinant polynomial on a clipped spectral subspace:
one eigenvalue is zero in the hole block; the free ones are unchanged
apart from their prescribed multipliers. -/
theorem hole_block_det_data(M:Finset K)(l f:K→ℝ)(w:M→ℂ)(hw:mass w=1):
    ∃g:K→ℝ,(∀i∉M,g i=l i*f i)∧(∃p∈M,g p=0)∧
      detPoly (diagonal (fun i=>(l i:ℂ))*
        (diagonal (fun i=>((if i∈M then (1:ℝ) else f i):ℂ))-dyad (embedOn M w) (embedOn M w)))=
      (epoly univ g).map Complex.ofRealHom:=by
  let F:={i:K//i∉M}
  let e: (M⊕F)≃K:=Equiv.sumCompl (fun i:K=>i∈M)
  let e' := e.symm
  let D:Matrix K K ℂ:=diagonal (fun i=>(l i:ℂ))
  let B:Matrix K K ℂ:=diagonal (fun i=>((if i∈M then (1:ℝ) else f i):ℂ))-dyad (embedOn M w) (embedOn M w)
  let DW:Matrix M M ℂ:=diagonal (fun i=>(l i.val:ℂ))
  let DF:Matrix F F ℂ:=diagonal (fun i=>(l i.val:ℂ))
  let BF:Matrix F F ℂ:=diagonal (fun i=>(f i.val:ℂ))
  have cross(i:M)(j:F):i.val≠j.val:=by intro h;exact j.property (h ▸ i.property)
  have sameL(i j:M):i.val=j.val↔i=j:=by constructor;intro h;exact Subtype.ext h; rintro rfl;rfl
  have sameR(i j:F):i.val=j.val↔i=j:=by constructor;intro h;exact Subtype.ext h; rintro rfl;rfl
  have dRe:Matrix.reindex e' e' D=Matrix.fromBlocks DW 0 0 DF:=by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · change D i.val j.val=DW i j
      simp [D,DW,Matrix.diagonal_apply,sameL]
    · change D i.val j.val=0
      simp [D,Matrix.diagonal_apply,cross i j]
    · change D i.val j.val=0
      simp [D,Matrix.diagonal_apply,Ne.symm (cross j i)]
    · change D i.val j.val=DF i j
      simp [D,DF,Matrix.diagonal_apply,sameR]
  have bRe:Matrix.reindex e' e' B=Matrix.fromBlocks (holeProj w) 0 0 BF:=by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · change B i.val j.val=holeProj w i j
      simp [B,holeProj,Matrix.diagonal_apply,Matrix.one_apply,sameL,
        embedOn,i.property,j.property,dyad_apply]
    · change B i.val j.val=0
      simp [B,Matrix.diagonal_apply,cross i j,embedOn,i.property,j.property,dyad_apply]
    · change B i.val j.val=0
      simp [B,Matrix.diagonal_apply,Ne.symm (cross j i),embedOn,i.property,j.property,dyad_apply]
    · change B i.val j.val=BF i j
      simp [B,BF,Matrix.diagonal_apply,sameR,embedOn,i.property,j.property,dyad_apply]
  have mRe:Matrix.reindex e' e' (D*B)=
      Matrix.fromBlocks (DW*holeProj w) 0 0 (diagonal (fun i:F=>((l i.val*f i.val:ℝ):ℂ))) :=by
    have eMul:Matrix.reindex e' e' (D*B)=Matrix.reindex e' e' D*Matrix.reindex e' e' B:=by
      exact map_mul (Matrix.reindexAlgEquiv ℂ ℂ e') D B
    rw [eMul,dRe,bRe,Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero]
    unfold DF BF
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    apply congrArg Matrix.diagonal
    funext i
    rw [Complex.ofReal_mul]
  obtain ⟨ν,hν,p,hp⟩:=detPoly_hole_block (fun i:M=>l i.val) w hw
  let g(i:K):ℝ:=if hi:i∈M then ν ⟨i,hi⟩ else l i*f i
  have gF:∀i∉M,g i=l i*f i:=by intro i hi;simp [g,hi]
  have g0:g p.val=0:=by simp [g,p.property,hp]
  refine ⟨g,gF,⟨p.val,p.property,g0⟩,?_⟩
  have ep:epoly univ g=(epoly univ ν)*(epoly univ (fun i:F=>l i.val*f i.val)):=by
    unfold epoly
    rw [←e.prod_comp (fun i=>1+Polynomial.C (g i)*X),Fintype.prod_sum_type]
    have gl(i:M):g (e (Sum.inl i))=ν i:=by change g i.val=ν i;simp [g,i.property]
    have gr(i:F):g (e (Sum.inr i))=l i.val*f i.val:=by change g i.val=_;simp [g,i.property]
    simp only [gl,gr]
  change detPoly (D*B)=_
  rw [←detPoly_reindex_exact e' (D*B),mRe,detPoly_blocks]
  change detPoly (diagonal (fun i:M=>(l i.val:ℂ))*holeProj w)*
    detPoly (diagonal (fun i:F=>((l i.val*f i.val:ℝ):ℂ)))=_
  rw [hν,detPoly_diagonal_real,ep,Polynomial.map_mul]
end
end SchmidtCollar
#print axioms SchmidtCollar.hole_block_det_data
