module
public import AdaptedImage
public import FreeBaseChange
@[expose] public section
namespace QFreeProduct
noncomputable section
open Set Submodule Module Matrix QMatroidConnectivity
set_option linter.unusedSectionVars false
universe u
variable {F K:Type u}[Field F][Field K]
variable {E1 E2:Type*}[Fintype E1][DecidableEq E1][Fintype E2][DecidableEq E2]
variable {n1 n2:ℕ}
variable (f:F→+*K)(a:E1→Fin n1→K)(b:E2→Fin n2→K)
variable (r1:Submodule F (E1→F)→ℕ)(r2:Submodule F (E2→F)→ℕ)
variable (h1:∀U,representedRank f a U=r1 U)(h2:∀U,representedRank f b U=r2 U)
variable (hfull:n1=r1 ⊤)
variable (U:Submodule F ((E1→F)×(E2→F)))

include h1 h2 hfull
theorem blockRank_le_free (T:E2→Fin n1→K) :
    blockRank f a b T U≤freeRank r1 r2 U := by
  rw [blockRank_range]
  have h:=QFree.block_rank_le (leftLinear U f a) (offsetLinear U f a+(matrixLinear T).comp (coordLinear U f)) (rightLinear U f b)
  rw [left_rank,right_rank,h1,h2,Module.finrank_fin_fun,Module.finrank_fin_fun] at h
  unfold freeRank
  rw [←hfull]
  exact h

theorem blockRank_attains_free :
    ∃ T:E2→Fin n1→K,blockRank f a b T U=freeRank r1 r2 U := by
  obtain ⟨L,hL⟩:=QFree.block_rank_attains_offset (leftLinear U f a) (rightLinear U f b)
    (offsetLinear U f a) (coordLinear U f) (coordLinear_injective U f)
  let T:E2→Fin n1→K:=fun e=>L (Pi.single e 1)
  have he:matrixLinear T=L:=matrixLinear_columns L
  refine ⟨T,?_⟩
  rw [blockRank_range,he,hL,left_rank,right_rank,h1,h2,
    Module.finrank_fin_fun,Module.finrank_fin_fun,hfull]
  rfl


#print axioms blockRank_attains_free
end
end QFreeProduct
