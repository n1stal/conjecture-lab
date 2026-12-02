module
public import RankFlag
@[expose] public section
namespace QMatroidConnectivity
set_option linter.unusedSectionVars false
open Module
variable {F V:Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

theorem gap_eq_dim_of_not_le {L A:Submodule F V}(hd:dim L=1)(hn:¬L≤A) : gap A L=dim A := by
  have hlt:A⊓L<L := lt_of_le_of_ne inf_le_right (fun he=>hn (he ▸ inf_le_left))
  have h:=Submodule.finrank_lt_finrank_of_lt hlt
  change dim (A⊓L)<dim L at h
  rw [hd] at h
  have hz:dim (A⊓L)=0:=by omega
  simp [gap,hz]

theorem flagRank_circuit {L H C:Submodule F V}(hL:dim L=1)(hC:dim C=2)(hCH:C≤H)(hn:¬L≤C) : QCircuit (flagRank L H) C := by
  have hC1:=gap_eq_dim_of_not_le hL hn
  have hC2:gap C H=0:=by simp [gap,inf_eq_left.mpr hCH]
  constructor
  · simp [flagRank,hC1,hC2,hC]
  · intro A hA
    have hdim:=Submodule.finrank_lt_finrank_of_lt hA
    change dim A<dim C at hdim
    rw [hC] at hdim
    have hnA:¬L≤A:=fun he=>hn (he.trans hA.le)
    have hA1:=gap_eq_dim_of_not_le hL hnA
    have hA2:gap A H=0:=by simp [gap,inf_eq_left.mpr (hA.le.trans hCH)]
    unfold QIndependent flagRank
    rw [hA1,hA2]
    omega

theorem loop_rank_zero (L H:Submodule F V) : flagRank L H L=0 := by simp [flagRank,gap]

theorem no_circuit_with_loop {r:Submodule F V→ℕ}{L x z:Submodule F V}
    (hL:dim L=1)(h0:r L=0)(hn:¬x≤L)(hjoin:L≤x⊔z) :
    ¬ ∃ C,QCircuit r C∧x≤C∧z≤C := by
  rintro ⟨C,hC,hx,hz⟩
  have hl:L≤C:=hjoin.trans (sup_le hx hz)
  have hlt:L<C:=lt_of_le_of_ne hl (fun he=>hn (he.symm ▸ hx))
  have h:=hC.2 L hlt
  simp [QIndependent,h0,hL] at h

theorem flag_nontransitive {L H x y z:Submodule F V}
    (hL:dim L=1)(hx:dim x=1)(hy:dim y=1)(hz:dim z=1)
    (hxz:x≠z)(hxy:dim (x⊔y)=2)(hyz:dim (y⊔z)=2)
    (hxyH:x⊔y≤H)(hyzH:y⊔z≤H)(hnxy:¬L≤x⊔y)(hnyz:¬L≤y⊔z)
    (hxL:¬x≤L)(hjoin:L≤x⊔z) :
    ¬ (∀ x y z,rel (flagRank L H) x y → rel (flagRank L H) y z → rel (flagRank L H) x z) := by
  intro ht
  let X:{A:Submodule F V//dim A=1}:=⟨x,hx⟩
  let Y:{A:Submodule F V//dim A=1}:=⟨y,hy⟩
  let Z:{A:Submodule F V//dim A=1}:=⟨z,hz⟩
  have h1:rel (flagRank L H) X Y:=Or.inr ⟨x⊔y,flagRank_circuit hL hxy hxyH hnxy,le_sup_left,le_sup_right⟩
  have h2:rel (flagRank L H) Y Z:=Or.inr ⟨y⊔z,flagRank_circuit hL hyz hyzH hnyz,le_sup_left,le_sup_right⟩
  rcases ht X Y Z h1 h2 with he|hc
  · exact hxz (congrArg Subtype.val he)
  · exact no_circuit_with_loop hL (loop_rank_zero L H) hxL hjoin hc

#print axioms flag_nontransitive
end QMatroidConnectivity
