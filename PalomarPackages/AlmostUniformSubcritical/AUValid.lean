module
public import AUModel
public import RankFlag
@[expose] public section
namespace PureMulti
open Set Submodule Module
noncomputable section
variable {F:Type*}[Field F] {n k:ℕ}

theorem auRank_le (X:Submodule F (Fin n→F))(hX:finrank F X=k)(U:Submodule F (Fin n→F)):
    auRank X k U≤finrank F U ∧ auRank X k U≤k:=by
  classical
  unfold auRank
  split
  · rename_i he
    rw [he,hX]
    omega
  · omega

theorem auRank_valid (X:Submodule F (Fin n→F))(hX:finrank F X=k):
    QMatroidConnectivity.QRank (auRank X k):=by
  classical
  constructor
  · intro U
    exact (auRank_le X hX U).1
  · intro A B hAB
    by_cases hB:B=X
    · by_cases hA:A=X
      · rw [hA,hB]
      · have hlt:finrank F A<finrank F B:=by
          by_contra! hle
          exact hA ((Submodule.eq_of_le_of_finrank_le hAB hle).trans hB)
        rw [show auRank X k B=k-1 from by simp [auRank,hB]]
        have hA' := (auRank_le X hX A).1
        rw [hB,hX] at hlt
        omega
    · rw [show auRank X k B=min k (finrank F B) from by simp [auRank,hB]]
      obtain ⟨ha,hk⟩:=auRank_le X hX A
      have hdim:=Submodule.finrank_mono hAB
      omega
  · intro A B
    by_cases hAB:A≤B
    · rw [sup_eq_right.mpr hAB,inf_eq_left.mpr hAB,Nat.add_comm]
    by_cases hBA:B≤A
    · rw [sup_eq_left.mpr hBA,inf_eq_right.mpr hBA]
    have hiA:finrank F ↥(A⊓B)<finrank F A:=by
      by_contra! hle
      exact hAB (inf_eq_left.mp (Submodule.eq_of_le_of_finrank_le inf_le_left hle))
    have hiB:finrank F ↥(A⊓B)<finrank F B:=by
      by_contra! hle
      exact hBA (inf_eq_right.mp (Submodule.eq_of_le_of_finrank_le inf_le_right hle))
    have hd:=Submodule.finrank_sup_add_finrank_inf_eq A B
    have hs:=auRank_le X hX (A⊔B)
    have hi:=auRank_le X hX (A⊓B)
    by_cases hA:A=X <;> by_cases hB:B=X
    · exact (hAB (hA.trans hB.symm).le).elim
    · have ha:auRank X k A=k-1:=by simp [auRank,hA]
      have hb:auRank X k B=min k (finrank F B):=by simp [auRank,hB]
      have hdim:finrank F A=k:=by rw [hA,hX]
      omega
    · have ha:auRank X k A=min k (finrank F A):=by simp [auRank,hA]
      have hb:auRank X k B=k-1:=by simp [auRank,hB]
      have hdim:finrank F B=k:=by rw [hB,hX]
      omega
    · have ha:auRank X k A=min k (finrank F A):=by simp [auRank,hA]
      have hb:auRank X k B=min k (finrank F B):=by simp [auRank,hB]
      omega

#print axioms auRank_valid
end
end PureMulti
