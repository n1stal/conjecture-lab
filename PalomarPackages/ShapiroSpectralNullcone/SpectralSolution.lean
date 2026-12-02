module
public import SpectralLine
@[expose] public section
namespace ShapiroNullcone
open Equiv Matrix Polynomial ThieryHSOP ThieryField
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- Simultaneous square-zero weighted transposition matrices for every
finite-dimensional representation. The third power sum remains nonzero. -/
theorem universal_triangle_nullcone {F:Type*} [hF:Field F][hC:CharZero F][hA:IsAlgClosed F]
    (n:ℕ) (hn:3≤n):
    ∃x:Edge (Fin n)→F,ThieryField.edgePower x 1=0∧ThieryField.edgePower x 3=3∧
      ∀d (ρ:SpectralRep F n d),(weightedMatrix x ρ)^2=0:=by
  obtain ⟨w,hw⟩:=primitive_of_algebraically_closed (F:=F) 3 (by decide)
  have hs:1+w+w^2=0:=by
    have h:=hw.geom_sum_eq_zero (by decide : 1<3)
    simpa [Finset.sum_range_succ,add_assoc] using h
  let a:Fin n:=⟨0,by omega⟩
  let b:Fin n:=⟨1,by omega⟩
  let c:Fin n:=⟨2,by omega⟩
  have hab:a≠b:=by intro h;have h':=congrArg Fin.val h; simp [a,b] at h'
  have hbc:b≠c:=by intro h;have h':=congrArg Fin.val h; simp [b,c] at h'
  have hca:c≠a:=by intro h;have h':=congrArg Fin.val h; simp [c,a] at h'
  refine ⟨triangleWeight hab hbc hca w,triangle_sum hab hbc hca w hs,
    triangle_cube_sum hab hbc hca w hw.pow_eq_one,?_⟩
  intro d ρ
  rw [triangle_matrix]
  exact triangle_square ρ hab hbc hca w hw.pow_eq_one hs

/-- Even the full spectral family across every matrix representation of
the vertex permutation group is not a homogeneous parameter system. -/
theorem universal_spectral_parameters_fail (K:Type*) [hK:Field K][hC:CharZero K]
    (n:ℕ) (hn:3≤n):¬IsSpectralParameterSystem K n:=by
  obtain ⟨x,h1,h3,hAll⟩:=universal_triangle_nullcone (F:=AlgebraicClosure K) n hn
  have hdeg:0<(evalLine (K:=K) x (edgePoly K n 3)).natDegree:=by
    rw [evalLine_edgePoly,h3,Polynomial.natDegree_C_mul (by norm_num),
      Polynomial.natDegree_X_pow]
    decide
  have hNot:=spectral_not_integral (K:=K) x h1
    (fun d ρ=>hAll d (extensionRep (F:=AlgebraicClosure K) ρ)) (edgePoly K n 3) hdeg
  intro h
  apply hNot
  exact IsIntegral.of_mem_of_fg (invariantsOverSpectra (K:=K) n)
    ((spectralParameter_iff_FG n).mp h) (edgePoly K n 3) (edgePoly_invariant K n 3)

#print axioms universal_triangle_nullcone
#print axioms universal_spectral_parameters_fail
end
end ShapiroNullcone
