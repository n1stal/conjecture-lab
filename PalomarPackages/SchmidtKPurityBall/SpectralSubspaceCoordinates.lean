module
public import SpectralHoleCompression

@[expose] public section
open Finset Matrix Complex PPTBoundary SchmidtTwo QubitCollar
open scoped BigOperators ComplexConjugate ComplexOrder Matrix.Norms.Frobenius
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
variable {K:Type*}[Fintype K][DecidableEq K]

def embedOn (M:Finset K)(w:M→ℂ):K→ℂ:=fun i=>if hi:i∈M then w ⟨i,hi⟩ else 0
def subspaceColumns(U:unitary (Matrix K K ℂ))(M:Finset K):Matrix K M ℂ:=
  fun i j=>(U:Matrix K K ℂ) i j.val

theorem embedOn_mass(M:Finset K)(w:M→ℂ):mass (embedOn M w)=mass w:=by
  let e:=Equiv.sumCompl (fun i:K=>i∈M)
  unfold mass
  rw [←e.sum_comp (fun i=>normSq (embedOn M w i)),Fintype.sum_sum_type]
  simp [e,embedOn,Equiv.sumCompl_apply_inl,Equiv.sumCompl_apply_inr]
  apply sum_eq_zero
  intro i _
  simp [i.property]

theorem subspaceColumns_iso(U:unitary (Matrix K K ℂ))(M:Finset K):
    (subspaceColumns U M)ᴴ*subspaceColumns U M=1:=by
  ext i j
  change linf (fun a=>(U:Matrix K K ℂ) a i.val) (fun a=>(U:Matrix K K ℂ) a j.val)=_
  rw [isometry_col_inner (U:Matrix K K ℂ) U.property.1,Matrix.one_apply]
  have eq:(i.val=j.val)↔i=j:=by constructor;intro h;exact Subtype.ext h; rintro rfl;rfl
  simp only [eq]

theorem subspaceColumns_action(U:unitary (Matrix K K ℂ))(M:Finset K)(w:M→ℂ):
    subspaceColumns U M*ᵥw=(U:Matrix K K ℂ)*ᵥembedOn M w:=by
  let e:=Equiv.sumCompl (fun i:K=>i∈M)
  funext a
  unfold subspaceColumns
  simp only [Matrix.mulVec,dotProduct]
  rw [←e.sum_comp (fun i=>(U:Matrix K K ℂ) a i*embedOn M w i),Fintype.sum_sum_type]
  simp [e,embedOn,Equiv.sumCompl_apply_inl,Equiv.sumCompl_apply_inr]
  apply sum_eq_zero
  intro i _
  simp [i.property]

theorem subspaceColumns_projector(U:unitary (Matrix K K ℂ))(M:Finset K):
    subspaceColumns U M*(subspaceColumns U M)ᴴ=specM U (holeIndicator M):=by
  let V:Matrix K K ℂ:=U
  ext a b
  unfold specM
  change (subspaceColumns U M*(subspaceColumns U M)ᴴ) a b=
    (V*diagonal (fun i=>((holeIndicator M i):ℂ))*Vᴴ) a b
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,subspaceColumns]
  calc
    _=∑i∈M,V a i*conj (V b i):=M.sum_coe_sort (fun i:K=>V a i*conj (V b i))
    _=∑i,(V a i*(holeIndicator M i:ℂ))*conj (V b i):=by
      have e0:(∑j∈M,V a j*conj (V b j))=∑j:K,if j∈M then V a j*conj (V b j) else 0:=by
        rw [←sum_filter]
        simp
      rw [e0]
      apply sum_congr rfl
      intro i _
      by_cases hi:i∈M <;> simp [holeIndicator,hi]
    _=∑j,(∑l,V a l*diagonal (fun i=>((holeIndicator M i):ℂ)) l j)*conj (V b j):=by
      apply sum_congr rfl
      intro i _
      simp [Matrix.diagonal_apply,mul_ite]

theorem subspaceComplement_spectral(U:unitary (Matrix K K ℂ))(M:Finset K):
    orthoCompProj (subspaceColumns U M)=specM U (fun i=>if i∈M then 0 else 1):=by
  unfold orthoCompProj
  rw [subspaceColumns_projector,←specM_one U,specM_sub]
  congr 1
  funext i
  by_cases hi:i∈M <;> simp [holeIndicator,hi]

theorem specM_unitary_action(U:unitary (Matrix K K ℂ))(f:K→ℝ)(w:K→ℂ):
    specM U f*ᵥ((U:Matrix K K ℂ)*ᵥw)=(U:Matrix K K ℂ)*ᵥ(diagonal (fun i=>(f i:ℂ))*ᵥw):=by
  let V:Matrix K K ℂ:=U
  have h:specM U f*V=V*diagonal (fun i=>(f i:ℂ)):=by
    unfold specM
    rw [Matrix.mul_assoc (V*diagonal _),show Vᴴ*V=1 from U.property.1,Matrix.mul_one]
  rw [Matrix.mulVec_mulVec,h,←Matrix.mulVec_mulVec]

theorem embedded_fixed_by_diag(M:Finset K)(w:M→ℂ)(f:K→ℝ):
    diagonal (fun i=>((if i∈M then (1:ℝ) else f i):ℂ))*ᵥembedOn M w=embedOn M w:=by
  funext i
  simp only [Matrix.mulVec,dotProduct,Matrix.diagonal_apply,ite_mul,zero_mul,sum_ite_eq]
  by_cases hi:i∈M <;> simp [embedOn,hi]
end
end SchmidtCollar
#print axioms SchmidtCollar.subspaceColumns_action
#print axioms SchmidtCollar.subspaceComplement_spectral
