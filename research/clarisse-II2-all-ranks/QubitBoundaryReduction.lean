module
public import QubitRadialEndpoint
public import QubitHermitianQuadratic
public import QubitKernelVectors

@[expose] public section
open Matrix Complex Finset PPTBoundary
open scoped ComplexConjugate ComplexOrder BigOperators
namespace QubitCollar
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 3500
set_option maxHeartbeats 400000
variable {J:Type*}[DecidableEq J][Fintype J]
theorem contract_swap (S:Matrix J Unit ℂ) (h:(1-Sᴴ*S).PosSemidef):(1-S*Sᴴ).PosSemidef:=by
  let A:Matrix J J ℂ:=1
  let C:Matrix Unit Unit ℂ:=1
  let :Invertible (1:Matrix J J ℂ):=invertibleOne
  let :Invertible (1:Matrix Unit Unit ℂ):=invertibleOne
  have g:(fromBlocks (1:Matrix J J ℂ) S Sᴴ (1:Matrix Unit Unit ℂ)).PosSemidef:=
    (Matrix.PosDef.fromBlocks₁₁ S _ Matrix.PosDef.one).2 (by simpa using h)
  simpa using (Matrix.PosDef.fromBlocks₂₂ _ S Matrix.PosDef.one).mp g
theorem defect_hermitian (a S:Matrix J Unit ℂ) (T D:Matrix J J ℂ) (t:ℝ) (hK:(Kmat a T D t).PosDef):
   (defect a S T D t).IsHermitian:=
  (Matrix.isHermitian_one.sub (Matrix.posSemidef_conjTranspose_mul_self S).isHermitian).sub
   (hK.inv.posSemidef.conjTranspose_mul_mul_same (Hmat a S T)).isHermitian
theorem unit_herm_zero (M:Matrix Unit Unit ℂ) (hm:M.IsHermitian) (hr:(M () ()).re=0):M=0:=by
  have z:=congrArg Complex.im (hm.apply () ())
  simp only [Complex.star_def,Complex.conj_im] at z
  ext i j;cases i;cases j
  apply Complex.ext
  · exact hr
  · change (M () ()).im=0;linarith
theorem saturated_PPT (a S:Matrix J Unit ℂ) (T D:Matrix J J ℂ) (t:ℝ) (ha:aᴴ*a=1)
    (hK:(Kmat a T D t).PosDef) [Invertible (Kmat a T D t)]
    (hD:(D-T*Tᴴ-t^2 • (1:Matrix J J ℂ)).PosSemidef) (hd:defect a S T D t=0):
   ((qm (aMat a T D t) (bMat a S T t)).PosSemidef ∧
    (HildebrandPhysical.pt (qm (aMat a T D t) (bMat a S T t))).PosSemidef) ∧
    qm (aMat a T D t) (bMat a S T t) * kQ a t=0 ∧
    HildebrandPhysical.pt (qm (aMat a T D t) (bMat a S T t)) *
      kR a S ((Kmat a T D t)⁻¹*Hmat a S T) T t=0:=by
  have hs:1-Sᴴ*S=(Hmat a S T)ᴴ*(Kmat a T D t)⁻¹*(Hmat a S T):=sub_eq_zero.mp hd
  have sl:(1-Sᴴ*S).PosSemidef:=hs ▸ hK.inv.posSemidef.conjTranspose_mul_mul_same _
  have sr:=(contract_swap S sl).smul (sq_nonneg t)
  have tail:(D-(t:ℂ)^2 •(S*Sᴴ)-T*Tᴴ).PosSemidef:=by
    convert hD.add sr using 1
    rw [smul_sub]
    ext i j
    simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,Complex.real_smul,Complex.ofReal_pow];ring
  constructor
  · apply (physical_ellipsoid_PPT_iff a S T D t ha hK).2
    refine ⟨tail,?_⟩;rw [hd,smul_zero];exact Matrix.PosSemidef.zero
  · refine ⟨physical_first_kernel _ _ _ _ _ ha,physical_second_kernel _ _ _ _ _ _ ?_ ?_⟩
    · rw [←Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (Matrix.isUnit_det_of_invertible _),Matrix.one_mul]
    · simpa [Matrix.mul_assoc] using hs
/-- For a genuine normalized qubit Schur chart with the indicated open
margin, every ordinary PPT-entangled input leads to a PPT-entangled endpoint
where the two explicit (physical, partially-transposed) kernel equations hold. -/
theorem radial_double_kernel_of_entangled (a v:Matrix J Unit ℂ) (T D:Matrix J J ℂ) (t y:ℝ)
  (ha:aᴴ*a=1) (hv:vᴴ*v=1) (ht:t≠0) (hK:(Kmat a T D t).PosDef)[Invertible (Kmat a T D t)]
  (hD:(D-T*Tᴴ-t^2 • (1:Matrix J J ℂ)).PosSemidef) (hc:qcC (T*a) (Kmat a T D t)⁻¹<0)
  (hp:(radialState a v T D t y).PosSemidef ∧ (HildebrandPhysical.pt (radialState a v T D t y)).PosSemidef)
  (ne:¬Separable (radialState a v T D t y)):
  ∃z:ℝ,¬Separable (radialState a v T D t z) ∧
    ((radialState a v T D t z).PosSemidef ∧ (HildebrandPhysical.pt (radialState a v T D t z)).PosSemidef) ∧
    radialState a v T D t z * kQ a t=0 ∧
    HildebrandPhysical.pt (radialState a v T D t z) *
       kR a (z •v) ((Kmat a T D t)⁻¹*Hmat a (z •v) T) T t=0:=by
  have hg:=hK.inv.posSemidef.conjTranspose_mul_mul_same (Tᴴ*v)
  have p1:= (Complex.nonneg_iff.mp (hg.diag_nonneg (i:=()))).1
  have pos:0<qcA v (Tᴴ*v) (Kmat a T D t)⁻¹:=by
    unfold qcA; rw [hv,Matrix.add_apply]; norm_num only [Matrix.one_apply_eq,Complex.add_re,Complex.one_re]; linarith
  obtain ⟨z,hz,hne⟩:=radial_nonsep_on_root a v T D t y _ _ _ pos hc (quadratic_le_for_PPT a v T D t y ht ha hK hp) ne
  rw [←defect_radial_exact] at hz
  have hz0:=unit_herm_zero _ (defect_hermitian a (z •v) T D t hK) (neg_eq_zero.mp hz)
  exact ⟨z,hne,saturated_PPT a (z •v) T D t ha hK hD hz0⟩
#print axioms radial_double_kernel_of_entangled
end
end QubitCollar
