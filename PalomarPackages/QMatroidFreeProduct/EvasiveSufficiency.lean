module
public import EvasiveLinear
@[expose] public section
namespace QFreeProduct
noncomputable section
open Set Submodule Module Matrix LinearMap QMatroidConnectivity
set_option linter.unusedSectionVars false
universe u
variable {F K:Type u}[hF:Field F][hK:Field K]
variable {E1 E2:Type*}[hE1:Fintype E1][hDec1:DecidableEq E1][hE2:Fintype E2][hDec2:DecidableEq E2]
variable {n1 n2:ℕ}
variable (f:F→+*K)(a:E1→Fin n1→K)(b:E2→Fin n2→K)(T:E2→Fin n1→K)

abbrev uniformRank {V:Type*}[hA:AddCommGroup V][hM:Module F V] (k:ℕ) (U:Submodule F V):ℕ :=
  min k (finrank F U)

def EvasivePreimage : Prop :=
  ∀H:Submodule K ((Fin n1→K)×(Fin n2→K)),
    finrank K H+1=n1+n2 →
    ¬leftAmbient (K:=K) (n1:=n1) (n2:=n2)≤H →
      finrank F (H.comap (blockSemilinear f a b T))<n1+n2

variable (h1:∀U,representedRank f a U=uniformRank n1 U)
variable (h2:∀U,representedRank f b U=uniformRank n2 U)
variable (hfull1:n1≤Fintype.card E1) (hfull2:n2≤Fintype.card E2)

include h1 h2 hfull1 hfull2 in
theorem uniform_rank_top (U:Submodule F ((E1→F)×(E2→F))) :
    freeRank (uniformRank n1) (uniformRank n2) U≤n1+n2 := by
  unfold freeRank uniformRank dim
  have hA:=Nat.min_le_left n1 (finrank F (firstSlice U))
  have hB:=Nat.min_le_left n2 (finrank F (secondProjection U))
  have hC:=Nat.min_le_left (min n1 (finrank F (⊤:Submodule F (E1→F))) -
      min n1 (finrank F (firstSlice U))) (finrank F (secondProjection U)-min n2 (finrank F (secondProjection U)))
  rw [finrank_top,Module.finrank_fintype_fun_eq_card,min_eq_left hfull1] at hC
  omega

include h1 h2 hfull1 hfull2 in
theorem full_test_of_evasive (he:EvasivePreimage f a b T)
    (U:Submodule F ((E1→F)×(E2→F)))
    (hU:freeRank (uniformRank n1) (uniformRank n2) U=n1+n2) :
    blockRank f a b T U=n1+n2 := by
  have hfull1' : n1=uniformRank n1 (⊤:Submodule F (E1→F)) := by
    change n1=min n1 (finrank F (⊤:Submodule F (E1→F)))
    rw [finrank_top,Module.finrank_fintype_fun_eq_card,min_eq_left hfull1]
  have hproj : n2≤finrank F (secondProjection U) := by
    unfold freeRank uniformRank dim at hU
    have hA:=Nat.min_le_left n1 (finrank F (firstSlice U))
    have hB:=Nat.min_le_right (min n1 (finrank F (⊤:Submodule F (E1→F))) -
      min n1 (finrank F (firstSlice U))) (finrank F (secondProjection U)-min n2 (finrank F (secondProjection U)))
    have hC:=Nat.min_le_right n2 (finrank F (secondProjection U))
    omega
  let P := semilinearImage (blockSemilinear f a b T) U
  have hP:finrank K P=blockRank f a b T U := rfl
  have hle : blockRank f a b T U≤n1+n2 :=
    (blockRank_le_free f a b (uniformRank n1) (uniformRank n2) h1 h2 hfull1' U T).trans_eq hU
  by_contra! hne
  have hlt:finrank K P<n1+n2 := by omega
  have hp : P.map (LinearMap.snd K (Fin n1→K) (Fin n2→K))=⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    change finrank K ((semilinearImage (blockSemilinear f a b T) U).map _) = n2
    rw [projection_span_eq]
    change representedRank f b (secondProjection U)=n2
    rw [h2]
    exact min_eq_left hproj
  have hleft:¬leftAmbient (K:=K) (n1:=n1) (n2:=n2)≤P := by
    intro H
    have hh:(LinearMap.inl K (Fin n1→K) (Fin n2→K)).range≤P := by
      rwa [LinearMap.range_inl]
    have htop:=contains_left_and_projects_top P hh hp
    rw [htop,finrank_top,Module.finrank_prod,Module.finrank_fin_fun,Module.finrank_fin_fun] at hlt
    omega
  obtain ⟨H,hPH,hE,hH⟩:=exists_hyperplane_avoiding P _ hleft
  rw [Module.finrank_prod,Module.finrank_fin_fun,Module.finrank_fin_fun] at hH
  have hsmall:=he H hH hE
  have hcontained:U≤H.comap (blockSemilinear f a b T) := by
    intro x hx
    exact hPH (subset_span ⟨x,hx,rfl⟩)
  have hdim:=Submodule.finrank_mono hcontained
  obtain ⟨T',hT'⟩:=blockRank_attains_free f a b (uniformRank n1) (uniformRank n2) h1 h2 hfull1' U
  have hd:=semilinearImage_dim_le (blockSemilinear f a b T') U
  change blockRank f a b T' U≤finrank F U at hd
  rw [hT',hU] at hd
  omega

#print axioms full_test_of_evasive
end
end QFreeProduct
