module
public import FanoGeometry
@[expose] public section
namespace CoordinateMulti
noncomputable section
open Set Module Submodule
set_option linter.unusedSectionVars false
variable {K V:Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem vamos_impossible (A B C D:Submodule K V)(m:ℕ)(hm:0<m)
    (hA:finrank K A=2*m)(hB:finrank K B=2*m)(hC:finrank K C=2*m)(hD:finrank K D=2*m)
    (hAB:finrank K (A⊔B:Submodule K V)=3*m)
    (hAC:finrank K (A⊔C:Submodule K V)=3*m)
    (hAD:finrank K (A⊔D:Submodule K V)=3*m)
    (hBC:finrank K (B⊔C:Submodule K V)=3*m)
    (hBD:finrank K (B⊔D:Submodule K V)=3*m)
    (hCD:finrank K (C⊔D:Submodule K V)=4*m)
    (hABC:finrank K (A⊔B⊔C:Submodule K V)=4*m)
    (hABD:finrank K (A⊔B⊔D:Submodule K V)=4*m):False:=by
  have hX:=Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [hA,hB,hAB] at hX
  have hcd:=Submodule.finrank_sup_add_finrank_inf_eq C D
  rw [hC,hD,hCD] at hcd
  have hC1:=Submodule.finrank_sup_add_finrank_inf_eq (A⊔C) (B⊔C)
  rw [show (A⊔C)⊔(B⊔C)=A⊔B⊔C by ac_rfl,hABC,hAC,hBC] at hC1
  have hD1:=Submodule.finrank_sup_add_finrank_inf_eq (A⊔D) (B⊔D)
  rw [show (A⊔D)⊔(B⊔D)=A⊔B⊔D by ac_rfl,hABD,hAD,hBD] at hD1
  have hCe:C=(A⊔C)⊓(B⊔C):=by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact le_inf le_sup_right le_sup_right
    · omega
  have hDe:D=(A⊔D)⊓(B⊔D):=by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact le_inf le_sup_right le_sup_right
    · omega
  have hXC:A⊓B≤C:=by
    rw [hCe]
    exact inf_le_inf le_sup_left le_sup_left
  have hXD:A⊓B≤D:=by
    rw [hDe]
    exact inf_le_inf le_sup_left le_sup_left
  have hle:=Submodule.finrank_mono (le_inf hXC hXD)
  omega

#print axioms vamos_impossible
end
end CoordinateMulti
