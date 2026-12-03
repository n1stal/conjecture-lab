module
public import SaturatingTiles

@[expose] public section
open Matrix Finset Complex
open scoped ComplexOrder ComplexConjugate BigOperators Kronecker Topology
namespace PPTBoundary
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem frame_dyad (U:Matrix I I ℂ) (V:Matrix J J ℂ) (q:I×J→ℂ) :
    frame U V (dyad q q)=dyad ((U⊗ₖV)*ᵥq) ((U⊗ₖV)*ᵥq) := by
  simp only [frame,dyad,vecMulVec_mul,mul_vecMulVec,star_mulVec]

theorem saturating_blockPositive_structure {H : Matrix (I×J) (I×J) ℂ}
    (hH : H.IsHermitian) (hb : SongChen.BP H) (he : (H*H).trace.re=H.trace.re^2) :
    ∃ q : I×J→ℂ, H=dyad q q ∨ H=HildebrandPhysical.pt (dyad q q) := by
  let M:=SongChen.ptRight H
  have hM:M.IsHermitian:=ptRight_hermitian hH
  let U:=hM.eigenvectorUnitary
  let V : Matrix I I ℂ := U
  let F:=firstFrame V H
  obtain ⟨hF,hP,ht,hs⟩:=unitary_frame_data hH hb U
  have eF : (F*F).trace.re=F.trace.re^2 := by dsimp [F,V]; rw [hs,ht,he]
  have hu : Vᴴ*V=1 := U.property.1
  let d : I→ℂ := fun i => (hM.eigenvalues i:ℂ)
  have md : M=V*diagonal d*Vᴴ := by
    simpa [V,U,d,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,Function.comp_def] using hM.spectral_theorem
  have fdiag : SongChen.ptRight F=diagonal d := by
    rw [show F=firstFrame V H from rfl,ptRight_firstFrame]
    change Vᴴ*M*V=diagonal d
    rw [md]
    calc
      _ = (Vᴴ*V)*diagonal d*(Vᴴ*V) := by simp only [Matrix.mul_assoc]
      _ = _ := by simp [hu]
  have htF (i j:I) (hij:i≠j) : (tile F i j).trace=0 := by
    rw [tiles_trace,fdiag,diagonal_apply_ne _ hij]
  obtain ⟨q,hq⟩:=saturating_tiles_dyad_or_pt hF hP eF htF
  let K : Matrix (I×J) (I×J) ℂ := V ⊗ₖ (1:Matrix J J ℂ)
  have hK : K∈unitary (Matrix (I×J) (I×J) ℂ) := kronecker_mem_unitary U.property (one_mem _)
  have hKK : K*Kᴴ=1 := hK.2
  have hr : frame V (1:Matrix J J ℂ) F=H := by
    change K*(Kᴴ*H*K)*Kᴴ=H
    calc
      _=(K*Kᴴ)*H*(K*Kᴴ) := by simp only [Matrix.mul_assoc]
      _=_ := by simp [hKK]
  rcases hq with hq|hq
  · change F=dyad q q at hq
    exact ⟨K *ᵥ q,Or.inl (by rw [← hr,hq,frame_dyad])⟩
  · refine ⟨(V.map conj⊗ₖ (1:Matrix J J ℂ))*ᵥq,Or.inr ?_⟩
    have hh : (V.map conj).map conj=V := by ext i j; simp [Matrix.map_apply]
    calc
      H=frame V (1:Matrix J J ℂ) (HildebrandPhysical.pt (dyad q q)) := by rw [←hq,hr]
      _=HildebrandPhysical.pt (frame (V.map conj) (1:Matrix J J ℂ) (dyad q q)) := by rw [pt_frame,hh]
      _=_ := by rw [frame_dyad]

theorem physical_saturating_normal {m n : ℕ} {W : Matrix (Fin m×Fin n) (Fin m×Fin n) ℂ}
    (hw:W.IsHermitian) (ht:W.trace=1) (hb:D5.S3.Resource.CompositeCones.blockPositive W)
    (hpur:purity W=1) :
    ∃ q : Fin m × Fin n → ℂ, (∑ p, normSq (q p))=1 ∧
      (W=dyad q q ∨ W=HildebrandPhysical.pt (dyad q q)) := by
  have hp : SongChen.BP W := by
    intro a b; rw [SongChen.quad_eq_dot]; exact hb _ _
  have he : (W*W).trace.re=W.trace.re^2 := by simpa [ht,purity] using hpur
  obtain ⟨q,hq⟩:=saturating_blockPositive_structure hw hp he
  refine ⟨q,?_,hq⟩
  have hqt : (dyad q q).trace=1 := by
    rcases hq with hh|hh
    · exact hh ▸ ht
    · rw [hh] at ht; exact ht
  have hh:=congrArg Complex.re hqt
  simpa [trace,diag_apply,Complex.mul_conj] using hh

#print axioms saturating_blockPositive_structure
#print axioms physical_saturating_normal
end
end PPTBoundary

