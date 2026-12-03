module
public import CommonFactorFamily

@[expose] public section
open Finset Matrix Complex PPTBoundary SchmidtTwo QubitCollar
open scoped BigOperators ComplexConjugate ComplexOrder
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 900000
variable {K I:Type*}[Fintype K][Fintype I][DecidableEq K][DecidableEq I]

theorem linf_matrix_congruence(Q:Matrix K I ℂ)(x y:I→ℂ):
    linf (Q*ᵥx) (Q*ᵥy)=linf x ((Qᴴ*Q)*ᵥy):=by
  unfold linf
  rw [Matrix.star_mulVec,←Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec]

theorem isometry_mass(Q:Matrix K I ℂ)(hq:Qᴴ*Q=1)(x:I→ℂ):mass (Q*ᵥx)=mass x:=by
  apply Complex.ofReal_injective
  rw [←linf_mass,linf_matrix_congruence,hq,Matrix.one_mulVec,linf_mass]

theorem isometry_eNorm(Q:Matrix K I ℂ)(hq:Qᴴ*Q=1)(x:I→ℂ):
    eNorm (Q*ᵥx)=eNorm x:=by
  have h:eNorm (Q*ᵥx)^2=eNorm x^2:=by rw [eNorm_sq,eNorm_sq,isometry_mass Q hq]
  exact ((sq_le_sq₀ (eNorm_nonneg _) (eNorm_nonneg _)).mp h.le).antisymm
    ((sq_le_sq₀ (eNorm_nonneg _) (eNorm_nonneg _)).mp h.ge)

theorem isometry_col_inner(Q:Matrix K I ℂ)(hq:Qᴴ*Q=1)(i j:I):
    linf (fun a=>Q a i) (fun a=>Q a j)=(if i=j then 1 else 0):=by
  have h:=congrFun (congrFun hq i) j
  change linf (fun a=>Q a i) (fun a=>Q a j)=_
  exact h.trans Matrix.one_apply

theorem isometry_col_mass(Q:Matrix K I ℂ)(hq:Qᴴ*Q=1)(i:I):mass (fun a=>Q a i)=1:=by
  have e:=isometry_col_inner Q hq i i
  rw [ite_eq_left rfl,linf_mass] at e
  exact_mod_cast e

theorem paired_basis_mass(i j:I)(hne:i≠j):
    mass (holeFrameScale •((Pi.single i 1: I→ℂ)+Pi.single j 1))=1:=by
  let v:I→ℂ:=holeFrameScale •((Pi.single i 1:I→ℂ)+Pi.single j 1)
  change mass v=1
  have u(i':I):normSq (v i')=(if i'=i∨i'=j then (1/2:ℝ) else 0):=by
    by_cases hi:i'=i <;> by_cases hj:i'=j
    · exact False.elim (hne (hi.symm.trans hj))
    · simp [v,Pi.single_apply,hi,hj,hne,hne.symm,holeFrameScale_norm]
    · simp [v,Pi.single_apply,hi,hj,hne,hne.symm,holeFrameScale_norm]
    · simp [v,Pi.single_apply,hi,hj]
  unfold mass
  simp_rw [u]
  have u2(i':I):(if i'=i∨i'=j then (1/2:ℝ) else 0)=
      (if i'=i then 1/2 else 0)+(if i'=j then 1/2 else 0):=by
    by_cases hi:i'=i <;> by_cases hj:i'=j
    · exact False.elim (hne (hi.symm.trans hj))
    · simp [hi,hj,hne,hne.symm]
    · simp [hi,hj,hne,hne.symm]
    · simp [hi,hj]
  simp_rw [u2]
  rw [sum_add_distrib]
  norm_num

theorem unit_basis_mass(i:I):mass (Pi.single i 1:I→ℂ)=1:=by
  unfold mass
  simp [Pi.single_apply]

/-- Split an arbitrary orthonormal-column hole along any unit vector
in its range. The complement constraints are actual orthonormal rows. -/
theorem orth_frame_split {r:ℕ}(Q:Matrix K (Fin (r+1)) ℂ)(hq:Qᴴ*Q=1)
    (w:Fin (r+1)→ℂ)(hw:mass w=1):
    ∃L:Matrix (Fin r) K ℂ,
      L*holeProj (Q*ᵥw)=L ∧ L*Lᴴ=1∧cofactorProj (Q*ᵥw) L=orthoCompProj Q:=by
  have hw0:w≠0:=by
    intro h
    simp [h,mass] at hw
  obtain ⟨U,j,c,he⟩:=vector_unitary_column hw0
  let M:Matrix (Fin (r+1)) (Fin (r+1)) ℂ:=U
  let V:=Q*M
  let u:K→ℂ:=fun i=>V i j
  let q:=Q*ᵥw
  have hV:Vᴴ*V=1:=by
    unfold V
    rw [Matrix.conjTranspose_mul]
    calc
      _ = Mᴴ*(Qᴴ*Q)*M:=by simp only [Matrix.mul_assoc]
      _ = _:=by rw [hq,Matrix.mul_one];exact U.property.1
  have hVV:V*Vᴴ=Q*Qᴴ:=by
    unfold V
    rw [Matrix.conjTranspose_mul]
    calc
      _ = Q*(M*Mᴴ)*Qᴴ:=by simp only [Matrix.mul_assoc]
      _ = _:=by rw [show M*Mᴴ=1 from U.property.2,Matrix.mul_one]
  have equ:q=c •u:=by
    unfold q
    rw [he,Matrix.mulVec_smul,Matrix.mulVec_mulVec]
    congr 1
    simp [u,V,M,Matrix.mulVec_single,Matrix.col_apply]
    funext i
    rfl
  have hq1:mass q=1:=by unfold q;rw [isometry_mass Q hq,hw]
  have hu1:mass u=1:=isometry_col_mass V hV j
  have hcn:‖c‖=1:=by
    have e:=eNorm_unit hq1
    rw [equ,eNorm_smul,eNorm_unit hu1,mul_one] at e
    exact e
  have hc:conj c*c=1:=by
    rw [←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,hcn,one_pow,Complex.ofReal_one]
  have hdy:dyad q q=dyad u u:=by
    rw [equ]
    ext i j'
    simp only [dyad_apply,Pi.smul_apply,smul_eq_mul,map_mul]
    calc
      _=(conj c*c)*(u i*conj (u j')):=by ring
      _=_:=by rw [hc,one_mul]
  let L:Matrix (Fin r) K ℂ:=fun i a=>conj (V a (j.succAbove i))
  have hL:L*ᵥq=0:=by
    rw [equ,Matrix.mulVec_smul]
    have hz:L*ᵥu=0:=by
      funext i
      change linf (fun a=>V a (j.succAbove i)) u=0
      rw [isometry_col_inner V hV,ite_eq_right (j.succAbove_ne i)]
    rw [hz,smul_zero]
  have Lh(a:K)(i:Fin r):Lᴴ a i=V a (j.succAbove i):=by
    rw [Matrix.conjTranspose_apply]
    change conj (conj (V a (j.succAbove i)))=V a (j.succAbove i)
    simp
  have hLL:L*Lᴴ=1:=by
    ext i i'
    have e:=congrFun (congrFun hV (j.succAbove i)) (j.succAbove i')
    change (L*Lᴴ) i i' = _
    have eq:(L*Lᴴ) i i'=(Vᴴ*V) (j.succAbove i) (j.succAbove i'):=by
      rw [Matrix.mul_apply,Matrix.mul_apply]
      apply sum_congr rfl
      intro x _
      rw [Lh,Matrix.conjTranspose_apply]
      rfl
    rw [eq,e,Matrix.one_apply,Matrix.one_apply]
    simp [Fin.succAbove_right_inj]
  refine ⟨L,?_,hLL,?_⟩
  · unfold holeProj
    rw [Matrix.mul_sub,Matrix.mul_one]
    have e:L*dyad q q=0:=by
      unfold dyad
      rw [Matrix.mul_vecMulVec,hL]
      ext i a
      simp [Matrix.vecMulVec_apply]
    rw [e,sub_zero]
  · have split:V*Vᴴ=dyad q q+Lᴴ*L:=by
      rw [hdy]
      ext a b
      rw [Matrix.mul_apply,Fin.sum_univ_succAbove _ j,Matrix.add_apply,Matrix.mul_apply,dyad_apply]
      simp only [Lh,u,L,Matrix.conjTranspose_apply,Complex.star_def]
    change holeProj q-Lᴴ*L=_
    unfold holeProj orthoCompProj
    rw [←hVV,split]
    abel

end
end SchmidtCollar
#print axioms SchmidtCollar.orth_frame_split
