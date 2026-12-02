module
public import DirectRank
@[expose] public section
namespace QDirectSum
noncomputable section
open Set Submodule Module QMatroidConnectivity
set_option linter.unusedSectionVars false
variable {F V W:Type*}[hFieldF:Field F][hAddV:AddCommGroup V][hModuleFV:Module F V][hDimFV:FiniteDimensional F V]
variable [hAddW:AddCommGroup W][hModuleFW:Module F W][hDimFW:FiniteDimensional F W]

theorem dim_modular (A B:Submodule F V):dim (A⊔B)+dim (A⊓B)=dim A+dim B :=
  Submodule.finrank_sup_add_finrank_inf_eq _ _

theorem projected_rank_sum_submod {r:Submodule F V→ℕ}{s:Submodule F W→ℕ}
    (hr:QRank r)(hs:QRank s)(A B:Submodule F (V×W)):
    r (firstProj (A⊔B))+s (secondProj (A⊔B))+
       (r (firstProj (A⊓B))+s (secondProj (A⊓B))) ≤
    r (firstProj A)+s (secondProj A)+(r (firstProj B)+s (secondProj B)) := by
  have h1:=hr.submodular (firstProj A) (firstProj B)
  have h2:=hs.submodular (secondProj A) (secondProj B)
  have h3:=hr.monotone (show firstProj (A⊓B)≤firstProj A⊓firstProj B from
    le_inf (firstProj_mono inf_le_left) (firstProj_mono inf_le_right))
  have h4:=hs.monotone (show secondProj (A⊓B)≤secondProj A⊓secondProj B from
    le_inf (secondProj_mono inf_le_left) (secondProj_mono inf_le_right))
  have he1:firstProj (A⊔B)=firstProj A⊔firstProj B:=Submodule.map_sup _ _ _
  have he2:secondProj (A⊔B)=secondProj A⊔secondProj B:=Submodule.map_sup _ _ _
  rw [he1,he2]
  omega

theorem directRank_qrank {r:Submodule F V→ℕ}{s:Submodule F W→ℕ}
    (hr:QRank r)(hs:QRank s):QRank (directRank r s) := by
  refine ⟨?_,?_,?_⟩
  · intro U
    have h:=directRank_le r s (U:=U) (X:=⊥) bot_le
    have h1:r (⊥:Submodule F V)=0:=by
      have hh:=hr.bounded ⊥
      simpa [dim] using hh
    have h2:s (⊥:Submodule F W)=0:=by
      have hh:=hs.bounded ⊥
      simpa [dim] using hh
    simpa [candidate,firstProj,secondProj,dim,h1,h2] using h
  · intro A B hAB
    obtain ⟨X,hXB,hX⟩:=directRank_attains r s B
    have hY:=directRank_le r s (U:=A) (X:=A⊓X) inf_le_left
    have h1:=hr.monotone (firstProj_mono (show A⊓X≤X from inf_le_right))
    have h2:=hs.monotone (secondProj_mono (show A⊓X≤X from inf_le_right))
    have hd:=dim_modular A X
    have hdim:dim (A⊔X)≤dim B:=Submodule.finrank_mono (sup_le hAB hXB)
    have ha:dim (A⊓X)≤dim A:=Submodule.finrank_mono inf_le_left
    have hx:dim X≤dim B:=Submodule.finrank_mono hXB
    rw [hX,candidate]
    unfold candidate at hY
    omega
  · intro A B
    obtain ⟨X,hXA,hX⟩:=directRank_attains r s A
    obtain ⟨Y,hYB,hY⟩:=directRank_attains r s B
    have hu:=directRank_le r s (U:=A⊔B) (X:=X⊔Y) (sup_le_sup hXA hYB)
    have hi:=directRank_le r s (U:=A⊓B) (X:=X⊓Y) (inf_le_inf hXA hYB)
    have hsup:dim (X⊔Y)≤dim (A⊔B):=Submodule.finrank_mono (sup_le_sup hXA hYB)
    have hinf:dim (X⊓Y)≤dim (A⊓B):=Submodule.finrank_mono (inf_le_inf hXA hYB)
    have hdx:dim X≤dim A:=Submodule.finrank_mono hXA
    have hdy:dim Y≤dim B:=Submodule.finrank_mono hYB
    have hm1:=dim_modular A B
    have hm2:=dim_modular X Y
    have hR:=projected_rank_sum_submod hr hs X Y
    rw [hX,hY,candidate,candidate]
    unfold candidate at hu hi
    omega

#print axioms directRank_qrank
end
end QDirectSum
