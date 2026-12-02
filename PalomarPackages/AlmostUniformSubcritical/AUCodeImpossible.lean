module
public import AUCodeRankBridge
public import AUObstructionGeneral
@[expose] public section
namespace PureMulti
open Set Submodule Module Matrix
noncomputable section
variable {F:Type*}[Field F] {n m k:ℕ}

theorem au_no_matrix_code_subcritical (X:Submodule F (Fin n→F))(hX:finrank F X=k)
    (hm:0<m)(hmn:m<n)(hk:1<k)(hk':k+1<n):
    ¬ ∃C:Submodule F (Matrix (Fin n) (Fin m) F),
       ∀U:Submodule F (Fin n→F),matrixCodeRank C U=m*auRank X k U:=by
  rintro ⟨C,hC⟩
  obtain ⟨D,hd,hmin,hfix⟩:=au_linearized_properties X hX (by omega) hm C hC
  have hW:finrank F (auDotOrth X)=n-k:=by rw [auDotOrth_dim_sub,hX]
  exact au_no_linear_code_subcritical m n k hm hmn hk hk' D (auDotOrth X) hW hd hmin hfix

theorem au_no_matrix_code_n_sub_one (X:Submodule F (Fin n→F))(hX:finrank F X=k)
    (hk:1<k)(hk':k+1<n):
    ¬ ∃C:Submodule F (Matrix (Fin n) (Fin (n-1)) F),
       ∀U:Submodule F (Fin n→F),matrixCodeRank C U=(n-1)*auRank X k U:=
  au_no_matrix_code_subcritical X hX (by omega) (by omega) hk hk'

theorem au_no_matrix_code_below_n_sub_one (X:Submodule F (Fin n→F))(hX:finrank F X=k)
    (hm:0<m)(hmn:m+1<n)(hk:0<k)(hk':k<n):
    ¬ ∃C:Submodule F (Matrix (Fin n) (Fin m) F),
       ∀U:Submodule F (Fin n→F),matrixCodeRank C U=m*auRank X k U:=by
  rintro ⟨C,hC⟩
  obtain ⟨D,hd,hmin,hfix⟩:=au_linearized_properties X hX hk' hm C hC
  have hW:finrank F (auDotOrth X)=n-k:=by rw [auDotOrth_dim_sub,hX]
  exact au_no_linear_code_below_n_sub_one m n k hm hmn hk hk' D (auDotOrth X) hW hd hmin hfix

#print axioms au_no_matrix_code_below_n_sub_one
#print axioms au_no_matrix_code_subcritical
#print axioms au_no_matrix_code_n_sub_one
end
end PureMulti
