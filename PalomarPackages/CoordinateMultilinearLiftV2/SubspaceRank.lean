module
public import PavingSource
@[expose] public section
namespace CoordinateMulti
noncomputable section
open Set Module Submodule Finset
set_option linter.unusedSectionVars false
variable {K V:Type*}[Field K][AddCommGroup V][Module K V][FiniteDimensional K V]

theorem disjoint_of_rank_add (A B:Submodule K V)
    (h:finrank K (A⊔B:Submodule K V)=finrank K A+finrank K B):Disjoint A B:=by
  have he:=Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [disjoint_iff,←Submodule.finrank_eq_zero]
  omega

theorem le_of_rank_sup (A B:Submodule K V)(h:finrank K (A⊔B:Submodule K V)=finrank K A):B≤A:=by
  have he:A=A⊔B:=Submodule.eq_of_le_of_finrank_eq le_sup_left h.symm
  exact he ▸ le_sup_right

theorem block_sizes_of_rank (A B C:Submodule K V)(m:ℕ)
    (hAB:finrank K (A⊔B:Submodule K V)=2*m)
    (hABC:finrank K (A⊔B⊔C:Submodule K V)=2*m):C≤A⊔B :=
  le_of_rank_sup _ _ (hABC.trans hAB.symm)

end
end CoordinateMulti
