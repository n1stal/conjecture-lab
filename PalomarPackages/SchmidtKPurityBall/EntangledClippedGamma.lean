module
public import HoleBlockDetData

@[expose] public section
open Finset Matrix Complex PPTBoundary SchmidtTwo SchmidtK QubitCollar Polynomial
open scoped BigOperators ComplexConjugate ComplexOrder Polynomial Matrix.Norms.Frobenius
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1200000
variable {A B:Type*}[Fintype A][Fintype B][DecidableEq A][DecidableEq B]

/-- Every sufficiently small free spectral multiplier has Gamma₂
positivity when the clipped spectral span contains an entangled
unit hole with a quantitative reduced-state spectral gap. Uses
actual noncommuting separable B and product-frame principal minors. -/
theorem entangled_clipped_gamma_two [Nonempty A][Nonempty B]{k:ℕ}(hk:2≤k)
    (hD:k<Fintype.card (A×B))
    (U:unitary (Mat A B))(l:A×B→ℝ)(hb:kBP k (specM U l))
    (M:Finset (A×B))(hM:M.card=k-1)
    (w:M→ℂ)(hw:mass w=1)(τ:ℝ)(hτ:0<τ)
    (hgap:((1-τ) •(1:Matrix B B ℂ)-reducedB (subspaceColumns U M*ᵥw)).PosSemidef)
    (f:A×B→ℝ)(hf:∑i∈Mᶜ,(f i-1)^2≤(entangledSeparableMargin τ)^2):
    gamma 2 Mᶜ (fun i=>l i*f i):=by
  let V:Mat A B:=U
  let Q:=subspaceColumns U M
  let q:=Q*ᵥw
  let g(i:A×B):ℝ:=if i∈M then 1 else f i
  let P:=holeProj q
  let C:=specM U g-dyad q q
  let H:=specM U l
  have dg:diagonal (fun i=>(g i:ℂ))=diagonal (fun i=>((if i∈M then (1:ℝ) else f i):ℂ)):=by
    apply congrArg Matrix.diagonal
    funext i
    by_cases hi:i∈M <;> simp [g,hi]
  have hq:mass q=1:=by unfold q;rw [isometry_mass Q (subspaceColumns_iso U M),hw]
  have hq':q=V*ᵥembedOn M w:=subspaceColumns_action U M w
  have hC:C.IsHermitian:=(specM_herm U g).sub (dyad_self_hermitian q)
  have fix:specM U g*ᵥq=q:=by
    rw [hq',specM_unitary_action U g]
    have e:diagonal (fun i=>(g i:ℂ))*ᵥembedOn M w=embedOn M w:=by
      rw [dg]
      exact embedded_fixed_by_diag M w f
    rw [e]
  have Cq:C*ᵥq=0:=by
    unfold C
    rw [Matrix.sub_mulVec,fix,dyad_mulVec_eq,linf_mass,hq,Complex.ofReal_one,one_smul,sub_self]
  have Cs:C*P=C:=by
    unfold P holeProj
    rw [Matrix.mul_sub,Matrix.mul_one]
    have e:C*dyad q q=0:=by unfold dyad;rw [Matrix.mul_vecMulVec,Cq];ext i j;simp [Matrix.vecMulVec_apply]
    rw [e,sub_zero]
  have rpos:0<entangledSeparableMargin τ:=by unfold entangledSeparableMargin;positivity
  have Cdist:‖C-P‖≤entangledSeparableMargin τ:=by
    apply (sq_le_sq₀ (norm_nonneg _) rpos.le).mp
    have e:C-P=specM U g-1:=by unfold C P holeProj;abel
    rw [e,frob_sq_eFrob,specM_dev]
    have h:(∑i,(g i-1)^2)=∑i∈Mᶜ,(f i-1)^2:=by
      rw [←sum_add_sum_compl M]
      have e0:(∑i∈M,(g i-1)^2)=0:=by
        apply sum_eq_zero
        intro i hi
        simp [g,hi]
      rw [e0,zero_add]
      apply sum_congr rfl
      intro i hi
      simp [g,mem_compl.mp hi]
    rwa [h]
  have Csep:Separable C:=entangled_relative_separable_ball q hq τ hτ.le hgap C hC Cs Cdist
  let D:Mat A B:=diagonal (fun i=>(l i:ℂ))
  let E:Mat A B:=diagonal (fun i=>(g i:ℂ))-dyad (embedOn M w) (embedOn M w)
  have Ceq:C=V*E*Vᴴ:=by
    unfold C E
    rw [hq',rectangular_map_dyad,Matrix.mul_sub,Matrix.sub_mul]
    rfl
  have HC:H*C=V*(D*E)*Vᴴ:=by
    unfold H
    rw [Ceq]
    change (V*D*Vᴴ)*(V*E*Vᴴ)=_
    calc
      _=V*D*(Vᴴ*V)*E*Vᴴ:=by simp only [Matrix.mul_assoc]
      _=_:=by rw [show Vᴴ*V=1 from U.property.1,Matrix.mul_one,Matrix.mul_assoc V D E]
  obtain ⟨μ,μF,⟨p,hp,μ0⟩,dp⟩:=hole_block_det_data M l f w hw
  have dp':detPoly (D*E)=(epoly univ μ).map Complex.ofRealHom:=by
    unfold D E
    rw [dg]
    exact dp
  have tot:gamma k univ μ:=by
    intro j hj
    have h:=noncommuting_frame_coeff H C (specM_herm U l) hb Csep j hj
    rw [HC,detPoly_unitary_similarity,dp',
      Polynomial.coeff_map,epoly_coeff] at h
    simpa using h
  have zeroDel:gamma k (univ.erase p) μ:=(gamma_zero_erase (mem_univ p) μ0).mp tot
  have mcard:(M.erase p).card=k-2:=by rw [card_erase_of_mem hp,hM];omega
  have sub:M.erase p⊆(univ:Finset (A×B)).erase p:=by
    intro i hi
    exact mem_erase.mpr ⟨(mem_erase.mp hi).1,mem_univ _⟩
  have card: k≤((univ:Finset (A×B)).erase p).card:=by rw [card_erase_of_mem (mem_univ p),card_univ];omega
  have rest:=gamma_delete_set sub (by omega: (M.erase p).card≤k) card zeroDel
  have eset:((univ:Finset (A×B)).erase p)\(M.erase p)=Mᶜ:=by
    ext i
    by_cases hi:i=p
    · subst i;simp [hp]
    · simp [hi]
  rw [mcard,show k-(k-2)=2 by omega,eset] at rest
  exact (gamma_congr (fun i hi=>μF i (mem_compl.mp hi))).mp rest

end
end SchmidtCollar
#print axioms SchmidtCollar.entangled_clipped_gamma_two
