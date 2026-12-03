module
public import ClarisseConeOps

@[expose] public section
open Finset Matrix Complex PPTBoundary QubitCollar SchmidtTwo SchmidtK
open scoped BigOperators ComplexConjugate ComplexOrder Kronecker
namespace ClarisseK2
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1600000
variable {A B J K:Type*}[Fintype A][Fintype B][Fintype J][Fintype K]
  [DecidableEq A][DecidableEq B][DecidableEq J][DecidableEq K]

theorem local_mulVec_prod (L:Matrix A J ℂ)(R:Matrix B K ℂ)(x:J→ℂ)(y:K→ℂ):
    (L⊗ₖR)*ᵥprodVec x y=prodVec (L*ᵥx) (R*ᵥy):=by
  ext p
  rcases p with ⟨i,j⟩
  simp only [Matrix.mulVec,dotProduct,prodVec,Matrix.kronecker_apply,Fintype.sum_prod_type]
  rw [sum_mul]
  apply sum_congr rfl
  intro u _
  rw [mul_sum]
  apply sum_congr rfl
  intro v _
  ring

theorem local_mulVec_rank (L:Matrix A J ℂ)(R:Matrix B K ℂ){z:J×K→ℂ}
    (hz:rankK 2 z):rankK 2 ((L⊗ₖR)*ᵥz):=by
  obtain ⟨x,y,rfl⟩:=hz
  refine ⟨fun k=>L*ᵥx k,fun k=>R*ᵥy k,?_⟩
  rw [mulVec_sum]
  simp_rw [local_mulVec_prod]

theorem rectangular_map_dyad {E F:Type*}[Fintype E][Fintype F]
    (L:Matrix E F ℂ)(z:F→ℂ):
    dyad (L*ᵥz) (L*ᵥz)=L*dyad z z*Lᴴ:=by
  simp [dyad,mul_vecMulVec,vecMulVec_mul,star_mulVec]

theorem local_SN2 (L:Matrix A J ℂ)(R:Matrix B K ℂ){X:Mat J K}(hX:schmidtK 2 X):
    schmidtK 2 ((L⊗ₖR)*X*(L⊗ₖR)ᴴ):=by
  obtain ⟨N,w,z,hw,hz,rfl⟩:=hX
  refine ⟨N,w,fun i=>(L⊗ₖR)*ᵥz i,hw,fun i=>local_mulVec_rank L R (hz i),?_⟩
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,rectangular_map_dyad]

/-- Exact finite PSD spectral decomposition with ordinary unit eigenvectors. -/
theorem PSD_unit_spectral {E:Type*}[Fintype E][DecidableEq E]
    (X:Matrix E E ℂ)(hX:X.PosSemidef):
    ∃l:E→ℝ,∃v:E→E→ℂ,(∀i,0≤l i)∧(∀i,mass (v i)=1)∧
      X=∑i,l i •dyad (v i) (v i):=by
  let U:=hX.isHermitian.eigenvectorUnitary
  let M:Matrix E E ℂ:=U
  let l:=hX.isHermitian.eigenvalues
  let v(i:E):E→ℂ:=fun j=>M j i
  have spec:X=M*diagonal (fun i=>(l i:ℂ))*Mᴴ:=by
    simpa [U,M,l,Matrix.star_eq_conjTranspose,Unitary.conjStarAlgAut_apply,Function.comp_def] using hX.isHermitian.spectral_theorem
  refine ⟨l,v,hX.eigenvalues_nonneg,?_,?_⟩
  · intro i
    have e:=congrArg (fun T:Matrix E E ℂ=>T i i) U.property.1
    change (Mᴴ*M) i i=(1:Matrix E E ℂ) i i at e
    rw [Matrix.mul_apply,Matrix.one_apply_eq] at e
    have h:linf (v i) (v i)=1:=by simpa [linf,dotProduct,v,Matrix.conjTranspose_apply,Complex.star_def] using e
    rw [linf_mass] at h
    exact_mod_cast h
  · rw [spec]
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,Matrix.sum_apply,Matrix.smul_apply,dyad_apply,Complex.real_smul,v]
    apply sum_congr rfl
    intro p _
    rw [Complex.star_def]
    ring

/-- The tensor product of two arbitrary PSD local matrices is a sum
of actual product rays (hence belongs to the Schmidt-2 cone). -/
theorem kronecker_PSD_SN2 [Nonempty A][Nonempty B]
    (P:Matrix A A ℂ)(Q:Matrix B B ℂ)(hP:P.PosSemidef)(hQ:Q.PosSemidef):
    schmidtK 2 (P⊗ₖQ):=by
  obtain ⟨l,u,hl,hu,eP⟩:=PSD_unit_spectral P hP
  obtain ⟨m,v,hm,hv,eQ⟩:=PSD_unit_spectral Q hQ
  let X(i:A)(j:B):Mat A B:=(l i*m j) •dyad (prodVec (u i) (v j)) (prodVec (u i) (v j))
  have hX(i:A)(j:B):schmidtK 2 (X i j):=
    SNk_smul (SN2_ray _ (rankK_prod 2 (by decide) _ _)) _ (mul_nonneg (hl i) (hm j))
  have e:P⊗ₖQ=∑i,∑j,X i j:=by
    ext p q
    rcases p with ⟨p,r⟩;rcases q with ⟨q,s⟩
    rw [eP,eQ]
    simp only [Matrix.kronecker_apply,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,dyad_apply,X,prodVec,map_mul,Complex.ofReal_mul]
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  rw [e]
  exact SN2_sum _ (fun i=>SN2_sum _ (hX i))

theorem complement_projection_PSD (L:Matrix A J ℂ)(hL:Lᴴ*L=1):
    ((1:Matrix A A ℂ)-L*Lᴴ).PosSemidef:=by
  let P:=L*Lᴴ
  have hP:P.IsHermitian:=by
    change (L*Lᴴ)ᴴ=L*Lᴴ
    rw [conjTranspose_mul,conjTranspose_conjTranspose]
  have p2:P*P=P:=by
    unfold P
    rw [←Matrix.mul_assoc,Matrix.mul_assoc L Lᴴ L,hL,Matrix.mul_one]
  let Q:=1-P
  have hQ:Q.IsHermitian:=Matrix.isHermitian_one.sub hP
  have q2:Q*Q=Q:=by
    unfold Q
    simp [Matrix.sub_mul,Matrix.mul_sub,p2]
  have e:Qᴴ*Q=Q:=by rw [hQ.eq,q2]
  change Q.PosSemidef
  rw [←e]
  exact Matrix.posSemidef_conjTranspose_mul_self Q

theorem lift_diagonal_pure [Nonempty A][Nonempty B][Nonempty J]
    (L:Matrix A J ℂ)(R:Matrix B J ℂ)(hL:Lᴴ*L=1)(hR:Rᴴ*R=1)
    (z:A×B→ℂ)(a:J→ℝ)(hz:(L⊗ₖR)*ᵥdiagVec a=z)
    (hdiag:schmidtK 2 ((1:Mat J J)+(14:ℝ) •dyad (diagVec a) (diagVec a))):
    schmidtK 2 ((1:Mat A B)+(14:ℝ) •dyad z z):=by
  let P:=L*Lᴴ
  let Q:=R*Rᴴ
  have hP:P.PosSemidef:=Matrix.posSemidef_self_mul_conjTranspose L
  have hQ:Q.PosSemidef:=Matrix.posSemidef_self_mul_conjTranspose R
  have hPc:((1:Matrix A A ℂ)-P).PosSemidef:=complement_projection_PSD L hL
  have hQc:((1:Matrix B B ℂ)-Q).PosSemidef:=complement_projection_PSD R hR
  have hleft:=kronecker_PSD_SN2 (1-P) (1:Matrix B B ℂ) hPc Matrix.PosSemidef.one
  have hright:=kronecker_PSD_SN2 P (1-Q) hP hQc
  have hc:schmidtK 2 ((1:Mat A B)-(P⊗ₖQ)):=by
    have e:((1:Matrix A A ℂ)-P)⊗ₖ(1:Matrix B B ℂ)+P⊗ₖ(1-Q)=(1:Mat A B)-(P⊗ₖQ):=by
      ext p q
      simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.kronecker_apply]
      rcases p with ⟨i,j⟩;rcases q with ⟨k,l⟩
      by_cases hi:i=k <;> by_cases hj:j=l <;>
        simp [Matrix.one_apply,Prod.mk.injEq,hi,hj] <;> ring
    rw [←e]
    exact SN2_add hleft hright
  have hm:=local_SN2 L R hdiag
  have he:(L⊗ₖR)*((1:Mat J J)+(14:ℝ) •dyad (diagVec a) (diagVec a))*(L⊗ₖR)ᴴ=
      (P⊗ₖQ)+(14:ℝ) •dyad z z:=by
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.mul_smul,Matrix.smul_mul,
      ←rectangular_map_dyad,hz,conjTranspose_kronecker,←mul_kronecker_mul]
  rw [he] at hm
  have h:=SN2_add hm hc
  have e:((P⊗ₖQ)+(14:ℝ) •dyad z z)+((1:Mat A B)-(P⊗ₖQ))=
      (1:Mat A B)+(14:ℝ) •dyad z z:=by abel
  rwa [e] at h

#print axioms local_SN2
#print axioms lift_diagonal_pure
end
end ClarisseK2

