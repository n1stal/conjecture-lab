module
public import RankFlag
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
@[expose] public section
namespace QMatroidConnectivity
open Module
set_option linter.unusedSectionVars false
noncomputable section
variable {F V:Type*} [hF : Field F] [hA : AddCommGroup V] [hM : Module F V] [hD : FiniteDimensional F V]

def dualRank (B:LinearMap.BilinForm F V)(r:Submodule F V→ℕ)(A:Submodule F V):ℕ :=
  dim A+r (B.orthogonal A)-r ⊤

theorem orth_sup (B:LinearMap.BilinForm F V)(A C:Submodule F V) :
    B.orthogonal (A⊔C)=B.orthogonal A⊓B.orthogonal C := by
  apply le_antisymm
  · exact le_inf (B.orthogonal_le le_sup_left) (B.orthogonal_le le_sup_right)
  · intro x hx
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro n hn
    rcases Submodule.mem_sup.mp hn with ⟨a,ha,c,hc,rfl⟩
    rw [map_add,LinearMap.add_apply,
      LinearMap.BilinForm.mem_orthogonal_iff.mp hx.1 a ha,LinearMap.BilinForm.mem_orthogonal_iff.mp hx.2 c hc,add_zero]

theorem gap_orth (B:LinearMap.BilinForm F V)(hB:B.Nondegenerate)(hr:B.IsRefl)(A S:Submodule F V) :
    gap (B.orthogonal A) S + dim A = dim (A⊔B.orthogonal S) := by
  have h1:=LinearMap.BilinForm.finrank_orthogonal hB A
  have h2:=LinearMap.BilinForm.finrank_orthogonal hB (A⊔B.orthogonal S)
  rw [orth_sup,LinearMap.BilinForm.orthogonal_orthogonal hB hr] at h2
  have h3:=Submodule.finrank_mono (inf_le_left : B.orthogonal A⊓S≤B.orthogonal A)
  have h4:=Submodule.finrank_le A
  have h5:=Submodule.finrank_le (A⊔B.orthogonal S)
  unfold gap dim at *
  omega

theorem dual_flagRank (B:LinearMap.BilinForm F V)(hB:B.Nondegenerate)(hr:B.IsRefl)
    (L H:Submodule F V)(hL:dim L=1)(hH:dim H=3)(hv:finrank F V=4) :
    dualRank B (flagRank L H)=flagRank (B.orthogonal H) (B.orthogonal L) := by
  funext A
  have h1:=gap_orth B hB hr A L
  have h2:=gap_orth B hB hr A H
  have h3:=LinearMap.BilinForm.finrank_orthogonal hB L
  have h4:=LinearMap.BilinForm.finrank_orthogonal hB H
  have ht:flagRank L H ⊤=2:=by
    simp [flagRank,gap,hL,hH,show dim (⊤:Submodule F V)=4 from by simpa [dim] using hv]
  rw [dualRank,ht]
  unfold flagRank
  rw [gap_eq_sup A (B.orthogonal H),gap_eq_sup A (B.orthogonal L)]
  change dim (B.orthogonal L)=_ at h3
  change dim (B.orthogonal H)=_ at h4
  change dim (B.orthogonal L)=finrank F V-dim L at h3
  change dim (B.orthogonal H)=finrank F V-dim H at h4
  rw [hv,hL] at h3
  rw [hv,hH] at h4
  have h5:=Submodule.finrank_mono (le_sup_right : B.orthogonal L≤A⊔B.orthogonal L)
  have h6:=Submodule.finrank_mono (le_sup_right : B.orthogonal H≤A⊔B.orthogonal H)
  change dim (B.orthogonal L)≤dim (A⊔B.orthogonal L) at h5
  change dim (B.orthogonal H)≤dim (A⊔B.orthogonal H) at h6
  omega

#print axioms dual_flagRank
end
end QMatroidConnectivity
