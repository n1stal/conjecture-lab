module
public import CompressionFrame

@[expose] public section
open Matrix Finset Complex
open scoped ComplexOrder ComplexConjugate BigOperators Kronecker
namespace PPTBoundary
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem vector_unitary_column {x : I→ℂ} (hx : x≠0) :
    ∃ (U : unitary (Matrix I I ℂ)) (j:I) (c:ℂ),
      x=c • ((U : Matrix I I ℂ) *ᵥ Pi.single j 1) := by
  let A : Matrix I I ℂ := vecMulVec x (star x)
  have hA : A.IsHermitian := by
    unfold Matrix.IsHermitian
    ext i j; simp [A,vecMulVec,conjTranspose_apply]; ring
  let U := hA.eigenvectorUnitary
  let M : Matrix I I ℂ := U
  let d : I → ℂ := fun i => (hA.eigenvalues i : ℂ)
  have hu : Mᴴ*M=1 := U.property.1
  have hv : M*Mᴴ=1 := U.property.2
  have h : A*M=M*diagonal d := by
    have hs : A=M*diagonal d*Mᴴ := by simpa [U,M,d,Matrix.star_eq_conjTranspose,Unitary.conjStarAlgAut_apply,Function.comp_def] using hA.spectral_theorem
    conv_lhs => rw [hs]
    simp only [Matrix.mul_assoc,hu,mul_one]
  have he : ∃ j, (star x ᵥ* M) j ≠ 0 := by
    by_contra! ho
    have h0 : star x ᵥ* M=0 := funext ho
    have hz : star x=0 := by
      have hm := congrArg (fun y : I→ℂ => y ᵥ* Mᴴ) h0
      simpa [Matrix.vecMul_vecMul,hv] using hm
    exact hx (by simpa using congrArg star hz)
  obtain ⟨j,hj⟩:=he
  refine ⟨U,j,d j / (star x ᵥ* M) j,?_⟩
  funext i
  have hz := congrFun (congrFun h i) j
  change (vecMulVec x (star x)*M) i j=(M*diagonal d) i j at hz
  rw [Matrix.vecMulVec_mul,Matrix.mul_diagonal] at hz
  change x i * (star x ᵥ* M) j = M i j * d j at hz
  change x i = d j / _ * (M *ᵥ Pi.single j 1) i
  simp only [Matrix.mulVec_single,Matrix.col_apply,MulOpposite.op_one,one_smul]
  field_simp; linear_combination hz

theorem compress_cscale (H : Matrix (I×J) (I×J) ℂ) (c:ℂ) (x:I→ℂ) :
    aliceCompress H (c • x)=(conj c*c) • aliceCompress H x := by
  ext a b
  simp only [aliceCompress,SongChen.compress,SongChen.quad,Pi.smul_apply,smul_eq_mul,
    map_mul,Matrix.smul_apply,Finset.mul_sum]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _; ring

theorem outer_cscale (u:J→ℂ) (c:ℂ) : SongChen.outer (c • u) = (conj c*c) • SongChen.outer u := by
  ext i j; simp [SongChen.outer_apply,Matrix.smul_apply]; ring

/-- All compressions are pure or zero, in rectangular dimensions, not just the
standard-basis compressions. Uses the prior rigorous finite phase-design identity. -/
theorem every_compression_outer {H : Matrix (I×J) (I×J) ℂ} (hH : H.IsHermitian)
    (hb : SongChen.BP H) (he : (H*H).trace.re=H.trace.re^2) (x : I→ℂ) :
    ∃ v:J→ℂ, aliceCompress H x=SongChen.outer v := by
  by_cases hx : x=0
  · subst x; exact ⟨0,by ext i j; simp [aliceCompress,SongChen.compress,SongChen.quad,SongChen.outer_apply]⟩
  obtain ⟨U,j,c,hx'⟩ := vector_unitary_column hx
  let F := firstFrame (U : Matrix I I ℂ) H
  obtain ⟨hf,hp,ht,hs⟩ := unitary_frame_data hH hb U
  have he' : (F*F).trace.re=F.trace.re^2 := by dsimp [F]; rw [hs,ht,he]
  have eq' := SongChen.equality_basis F hf hp he' j
  obtain ⟨v,hv⟩ := SongChen.psd_rankone_of_eq _ (SongChen.compress_psd F hf hp (Pi.single j 1)) eq'
  have hv' : aliceCompress F (Pi.single j 1)=SongChen.outer v := hv
  refine ⟨c • v,?_⟩
  rw [hx',compress_cscale,outer_cscale,← hv']; simp only [F,aliceCompress_firstFrame]

#print axioms every_compression_outer
end
end PPTBoundary

