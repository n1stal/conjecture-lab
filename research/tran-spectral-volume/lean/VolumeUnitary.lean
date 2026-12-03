module
public import VolumePolar
@[expose] public section
open Finset Matrix Complex Module End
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

/-- Simultaneous eigenbasis of two commuting Hermitian operators, constructing
the second basis inside each first eigenspace. -/
theorem commuting_symmetric_eigenbasis
    {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℂ E][FiniteDimensional ℂ E]
    (A B:E→ₗ[ℂ]E)(hA:A.IsSymmetric)(hB:B.IsSymmetric)(hc:Commute A B) :
    ∃ (b:OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E)
      (a c:Fin (Module.finrank ℂ E)→ℂ),
      (∀ i, A (b i)=a i • b i) ∧ (∀ i, B (b i)=c i • b i) :=by
  classical
  let M:=Module.End.Eigenvalues A
  letI:Fintype M:=Fintype.ofFinite M
  let V:M→Submodule ℂ E:=fun μ=>eigenspace A (μ:ℂ)
  have invariant (μ:M):∀x∈V μ,B x∈V μ:=by
    intro x hx
    change x∈eigenspace A (μ:ℂ) at hx
    change B x∈eigenspace A (μ:ℂ)
    rw [mem_eigenspace_iff] at hx ⊢
    have hh:=congrArg (fun T:E→ₗ[ℂ]E=>T x) hc.eq
    change A (B x)=B (A x) at hh
    rw [hh,hx,map_smul]
  let R(μ:M):V μ→ₗ[ℂ]V μ:=B.restrict (invariant μ)
  have hR(μ:M):(R μ).IsSymmetric:=hB.restrict_invariant (invariant μ)
  let r(μ:M):=Module.finrank ℂ (V μ)
  let b0(μ:M):OrthonormalBasis (Fin (r μ)) ℂ (V μ):=(hR μ).eigenvectorBasis rfl
  let hsum:=hA.direct_sum_isInternal
  let horth:=hA.orthogonalFamily_eigenspaces'
  let b1:=DirectSum.IsInternal.collectedOrthonormalBasis horth hsum b0
  have b1co(i:Σ μ:M, Fin (r μ)):b1 i=(b0 i.1 i.2:E):=by
    simp [b1,DirectSum.IsInternal.collectedOrthonormalBasis]
  have card: Fintype.card (Σ μ:M, Fin (r μ))=Module.finrank ℂ E:=
    (Module.finrank_eq_card_basis b1.toBasis).symm
  let eqv:=Fintype.equivFinOfCardEq card
  let b:=b1.reindex eqv
  let a:Fin (Module.finrank ℂ E)→ℂ:=fun i=>(eqv.symm i).1
  let c:Fin (Module.finrank ℂ E)→ℂ:=fun i=>
    ((hR (eqv.symm i).1).eigenvalues rfl (eqv.symm i).2:ℂ)
  refine ⟨b,a,c,?_,?_⟩
  · intro i
    have mem:(b1 (eqv.symm i))∈V (eqv.symm i).1:=
      hsum.collectedOrthonormalBasis_mem horth b0 (eqv.symm i)
    change b1 (eqv.symm i)∈eigenspace A (a i) at mem
    simpa [b] using (mem_eigenspace_iff.mp mem)
  · intro i
    let z:=eqv.symm i
    have h: R z.1 (b0 z.1 z.2)= (((hR z.1).eigenvalues rfl z.2:ℝ):ℂ) • b0 z.1 z.2 :=
      (hR z.1).apply_eigenvectorBasis rfl z.2
    have e:=congrArg (fun u:V z.1=>(u:E)) h
    change B (b0 z.1 z.2:E)=c i • (b0 z.1 z.2:E) at e
    simpa [b,b1co,z] using e

theorem euclideanLin_mul (A B:Matrix J J ℂ):
    Matrix.toEuclideanLin (A*B)= (Matrix.toEuclideanLin A) * (Matrix.toEuclideanLin B):=by
  simp only [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.toLin_mul _ _ _ A B

/-- A unitary matrix has an orthonormal eigenbasis with unimodular eigenvalues. -/
theorem exists_unitary_diagonalization (U:unitary (Matrix J J ℂ)):
    ∃(V:unitary (Matrix J J ℂ))(z:J→ℂ),
      (∀i,‖z i‖=1) ∧ (U:Matrix J J ℂ)=(V:Matrix J J ℂ)*diagonal z*(V:Matrix J J ℂ)ᴴ:=by
  classical
  let u:Matrix J J ℂ:=U
  let A:Matrix J J ℂ:=(1/2:ℂ) • (u+uᴴ)
  let B:Matrix J J ℂ:=(-Complex.I/2:ℂ) • (u-uᴴ)
  have aHerm:A.IsHermitian:=by
    unfold A Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_add,conjTranspose_conjTranspose]
    simp [Complex.star_def,add_comm]
  have bHerm:B.IsHermitian:=by
    unfold B Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_sub,conjTranspose_conjTranspose]
    have ee:star (-Complex.I/2:ℂ)=-(-Complex.I/2:ℂ):=by simp [Complex.star_def]; ring
    rw [ee,show uᴴ-u=-(u-uᴴ) by abel,smul_neg,neg_smul,neg_neg]
  have u1:uᴴ*u=1:=U.property.1
  have u2:u*uᴴ=1:=U.property.2
  have ab:Commute A B:=by
    change A*B=B*A
    unfold A B
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    rw [mul_comm (1/2:ℂ)]
    congr 1
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,u1,u2]
    abel
  have ueq:u=A+Complex.I • B:=by
    unfold A B
    rw [smul_smul]
    have h:Complex.I*(-Complex.I/2)=1/2:=by linear_combination (-1/2:ℂ)*Complex.I_mul_I
    rw [h,←smul_add]
    rw [show u+uᴴ+(u-uᴴ)=u+u by abel,←two_smul ℂ u,smul_smul]
    norm_num
  let a:=Matrix.toEuclideanLin A
  let b:=Matrix.toEuclideanLin B
  have comm:Commute a b:=by
    change a*b=b*a
    rw [←euclideanLin_mul,←euclideanLin_mul,ab.eq]
  obtain ⟨t,x,y,hx,hy⟩:=commuting_symmetric_eigenbasis a b
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr aHerm)
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr bHerm) comm
  let eqv:Fin (Module.finrank ℂ (EuclideanSpace ℂ J))≃J:=
    Fintype.equivOfCardEq (by simp [finrank_euclideanSpace])
  let t0:=t.reindex eqv
  let V0:Matrix J J ℂ:=(EuclideanSpace.basisFun J ℂ).toBasis.toMatrix t0.toBasis
  let V:unitary (Matrix J J ℂ):=⟨V0,(EuclideanSpace.basisFun J ℂ).toMatrix_orthonormalBasis_mem_unitary t0⟩
  let z:J→ℂ:=fun i=>x (eqv.symm i)+Complex.I*y (eqv.symm i)
  have vec(i:J): (Matrix.toEuclideanLin u) (t0 i)=z i • t0 i:=by
    have ul:Matrix.toEuclideanLin u=a+Complex.I • b:=by
      exact (congrArg Matrix.toEuclideanLin ueq).trans (by simp only [map_add,map_smul,a,b])
    rw [ul]
    change a (t0 i)+Complex.I • b (t0 i)=z i • t0 i
    simp only [t0,OrthonormalBasis.reindex_apply,hx,hy,z,smul_smul,add_smul]
  have vec'(i:J):u *ᵥ (fun k=>V0 k i)=fun k=>z i*V0 k i:=by
    have e:=congrArg (fun w:EuclideanSpace ℂ J=>w.ofLp) (vec i)
    have col:(fun k=>V0 k i)=(t0 i).ofLp:=rfl
    rw [col]
    change u *ᵥ (t0 i).ofLp = z i • (t0 i).ofLp
    simpa only [Matrix.toLpLin_apply,WithLp.ofLp_toLp,WithLp.ofLp_smul] using e
  have uv:u*V0=V0*diagonal z:=by
    ext i j
    rw [Matrix.mul_diagonal]
    have e:=congrFun (vec' j) i
    simpa [Matrix.mul_apply,Matrix.mulVec,dotProduct,mul_comm] using e
  have v1:V0ᴴ*V0=1:=V.property.1
  have v2:V0*V0ᴴ=1:=V.property.2
  have deq:u=V0*diagonal z*V0ᴴ:=by
    calc u=u*V0*V0ᴴ:=by rw [Matrix.mul_assoc,v2,Matrix.mul_one]
         _=_:=by rw [uv]
  refine ⟨V,z,?_,deq⟩
  have iz:(diagonal (fun i=>conj (z i)*z i):Matrix J J ℂ)=1:=by
    have e:(u*V0)ᴴ*(u*V0)=1:=by simp [conjTranspose_mul,Matrix.mul_assoc,←Matrix.mul_assoc uᴴ u,u1,←Matrix.mul_assoc V0ᴴ V0,v1]
    rw [uv,conjTranspose_mul,Matrix.diagonal_conjTranspose] at e
    simpa [Matrix.mul_assoc,←Matrix.mul_assoc V0ᴴ V0,v1,Matrix.diagonal_mul_diagonal,Complex.star_def,Function.comp_def] using e
  intro i
  have e:=congrArg (fun M:Matrix J J ℂ=>M i i) iz
  simp only [Matrix.diagonal_apply,ite_eq_left,Matrix.one_apply] at e
  rw [mul_comm,Complex.mul_conj] at e
  have er:=congrArg Complex.re e
  simp only [Complex.ofReal_re,Complex.one_re,Complex.normSq_eq_norm_sq] at er
  nlinarith [norm_nonneg (z i)]
#print axioms commuting_symmetric_eigenbasis
#print axioms exists_unitary_diagonalization
end
end AbsoluteVolume
