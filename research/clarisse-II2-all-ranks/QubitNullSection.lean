module
public import QubitProductFaces

@[expose] public section
open Matrix Complex Finset PPTBoundary SongChen
open scoped ComplexConjugate ComplexOrder BigOperators MatrixOrder
noncomputable section
namespace QubitCollar
variable {K:Type*} [Fintype K] [DecidableEq K]
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

def phv (θ:K→Fin 4):K→ℂ:=fun i=>phase (θ i)
theorem phase_dyads : (∑ θ:K→Fin 4,dyad (phv θ) (phv θ))=
    (Fintype.card (K→Fin 4):ℂ) • (1:Matrix K K ℂ) := by
  ext i j
  simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,dyad_apply,phv]
  by_cases h:i=j
  · subst j;simp [phase_mul_conj]
  · simp only [ite_eq_right h,mul_zero]
    have hh:=monomial_sum_unbalanced j i i i (by simp [Ne.symm h]) (by simp [Ne.symm h])
    convert hh using 1
    apply sum_congr rfl;intro θ _
    calc
      _ = (phase (θ i)*conj (phase (θ j)))*(phase (θ i)*conj (phase (θ i))) := by rw [phase_mul_conj,mul_one]
      _ = _ := by unfold phaseMonomial;ring

theorem map_dyad (L:Matrix K K ℂ) (a:K→ℂ) :
    dyad (L*ᵥa) (L*ᵥa)= L*dyad a a*Lᴴ := by
  simp [dyad,mul_vecMulVec,vecMulVec_mul,star_mulVec]

theorem phase_expectation_diag (e:K→ℂ) (θ:K→Fin 4) :
    quad (diagonal e) (phv θ)=(diagonal e).trace := by
  rw [quad_eq_dot]
  simp only [phv,mulVec_diagonal,dotProduct,trace,diag_apply,diagonal_apply_eq,Pi.star_apply,
    Pi.mul_apply,Complex.star_def]
  apply sum_congr rfl;intro i _
  calc
    _ = e i*(phase (θ i)*conj (phase (θ i))) := by ring
    _ = e i := by rw [phase_mul_conj,mul_one]

/-- Every PSD member of one Hermitian trace hyperplane is an *exact* positive
sum of pure rays vanishing on the defining Hermitian form. Singular M allowed. -/
theorem hermitian_null_section {M H:Matrix K K ℂ} (hM:M.PosSemidef) (hH:H.IsHermitian)
    (hz:(M*H).trace=0) :
    ∃ z:(K→Fin 4)→K→ℂ,(∀θ,quad H (z θ)=0) ∧
      M=(Fintype.card (K→Fin 4):ℂ)⁻¹ • ∑θ,dyad (z θ) (z θ) := by
  let L:=CFC.sqrt M
  have hL:L.IsHermitian:=(CFC.sqrt_nonneg M).posSemidef.isHermitian
  have hs:L*L=M:=CFC.sqrt_mul_sqrt_self M hM.nonneg
  let B:=Lᴴ*H*L
  have hb:B.IsHermitian:=isHermitian_conjTranspose_mul_mul L hH
  let U:=hb.eigenvectorUnitary
  let V:Matrix K K ℂ:=U
  let e:K→ℂ:=fun i=>hb.eigenvalues i
  have hu:Vᴴ*V=1:=U.property.1
  have hv:V*Vᴴ=1:=U.property.2
  have spec:B=V*diagonal e*Vᴴ:=by
    simpa [U,V,e,Matrix.star_eq_conjTranspose,Unitary.conjStarAlgAut_apply,Function.comp_def] using hb.spectral_theorem
  have qspec:Vᴴ*B*V=diagonal e:=by
    rw [spec]
    calc
      _ = (Vᴴ*V)*diagonal e*(Vᴴ*V) := by simp [Matrix.mul_assoc]
      _ = _ := by rw [hu,one_mul,mul_one]
  have he:(diagonal e).trace=0:=by
    rw [←qspec,Matrix.trace_mul_cycle,hv,one_mul]
    change (Lᴴ*H*L).trace=0
    rw [Matrix.trace_mul_cycle,hL.eq,hs,hz]
  let W:=L*V
  refine ⟨fun θ=>W*ᵥphv θ,?_,?_⟩
  · intro θ
    rw [quad_rotate]
    have hh:Wᴴ*H*W=diagonal e:=by
      change (L*V)ᴴ*H*(L*V)=_
      rw [conjTranspose_mul,←qspec];simp [B,Matrix.mul_assoc]
    rw [hh,phase_expectation_diag,he]
  · have hc:(Fintype.card (K→Fin 4):ℂ)≠0:=by exact_mod_cast Fintype.card_ne_zero
    have hd:W*Wᴴ=M:=by
      change L*V*(L*V)ᴴ=M
      rw [conjTranspose_mul,←mul_assoc,Matrix.mul_assoc L V Vᴴ,hv,mul_one,hL.eq,hs]
    simp only [map_dyad,←Finset.sum_mul,←Finset.mul_sum,phase_dyads,mul_smul_comm,
        smul_mul_assoc,mul_one,smul_smul,inv_mul_cancel₀ hc,one_smul,hd]
#print axioms hermitian_null_section
end QubitCollar
end
