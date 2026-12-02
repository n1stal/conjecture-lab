module
public import EvasiveSufficiency
public import FullRankTest
@[expose] public section
namespace QFreeProduct
noncomputable section
open Set Submodule Module Matrix LinearMap QMatroidConnectivity
set_option linter.unusedSectionVars false
universe u
variable {F K:Type u}[Field F][Field K]
variable {E1 E2:Type*}[Fintype E1][DecidableEq E1][Fintype E2][DecidableEq E2]
variable {n1 n2:ℕ}
variable (f:F→+*K)(a:E1→Fin n1→K)(b:E2→Fin n2→K)(T:E2→Fin n1→K)
variable (h1:∀U,representedRank f a U=uniformRank n1 U)
variable (h2:∀U,representedRank f b U=uniformRank n2 U)
variable (hfull1:n1≤Fintype.card E1) (hfull2:n2≤Fintype.card E2)

include hfull1 hfull2 in
theorem uniform_full_rank :
    freeRank (uniformRank n1) (uniformRank n2)
      (⊤:Submodule F ((E1→F)×(E2→F)))=n1+n2 := by
  have hA:firstSlice (⊤:Submodule F ((E1→F)×(E2→F)))=⊤ := by
    simp [firstSlice]
  have hB:secondProjection (⊤:Submodule F ((E1→F)×(E2→F)))=⊤ := by
    unfold secondProjection
    rw [Submodule.map_top,LinearMap.range_eq_top]
    intro x
    exact ⟨(0,x),rfl⟩
  unfold freeRank uniformRank
  rw [hA,hB,finrank_top,finrank_top,Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card,
    min_eq_left hfull1,min_eq_left hfull2,Nat.sub_self,Nat.zero_min,Nat.add_zero]

include h1 h2 hfull1 hfull2 in
theorem uniform_block_full :
    blockRank f a b T (⊤:Submodule F ((E1→F)×(E2→F)))=n1+n2 := by
  -- At the full ground space, left and right factor images have total rank
  -- n1+n2. The residual cokernel has dimension zero, independently of T.
  let U : Submodule F ((E1→F)×(E2→F)) := ⊤
  have hA:firstSlice U=⊤ := by simp [U,firstSlice]
  have hB:secondProjection U=⊤ := by
    unfold U secondProjection
    rw [Submodule.map_top,LinearMap.range_eq_top]
    intro x; exact ⟨(0,x),rfl⟩
  change blockRank f a b T U=n1+n2
  rw [blockRank_range, QFree.block_rank_formula]
  have ha : uniformRank n1 (⊤:Submodule F (E1→F))=n1 := by
    change min n1 (finrank F (⊤:Submodule F (E1→F)))=n1
    rw [finrank_top,Module.finrank_fintype_fun_eq_card,min_eq_left hfull1]
  have hb : uniformRank n2 (⊤:Submodule F (E2→F))=n2 := by
    change min n2 (finrank F (⊤:Submodule F (E2→F)))=n2
    rw [finrank_top,Module.finrank_fintype_fun_eq_card,min_eq_left hfull2]
  let A:=leftLinear U f a
  let C:=rightLinear U f b
  let B:=offsetLinear U f a + (matrixLinear T).comp (coordLinear U f)
  have hAr : finrank K A.range=n1 := by rw [show A=leftLinear U f a from rfl,left_rank,hA,h1,ha]
  have hCr : finrank K C.range=n2 := by rw [show C=rightLinear U f b from rfl,right_rank,hB,h2,hb]
  change finrank K A.range + finrank K C.range + finrank K (QFree.residualMap A B C).range=n1+n2
  rw [hAr,hCr]
  have hdim:=A.range.finrank_quotient_add_finrank
  rw [hAr,Module.finrank_fin_fun] at hdim
  have hle:finrank K (QFree.residualMap A B C).range≤finrank K ((Fin n1→K)⧸ A.range) :=
    (QFree.residualMap A B C).range.finrank_le
  change n1+n2+finrank K (QFree.residualMap A B C).range=n1+n2
  omega

include h1 h2 hfull1 hfull2 in
theorem uniform_evasive_sufficient [Finite F](he:EvasivePreimage f a b T) :
    ∀U:Submodule F ((E1→F)×(E2→F)),
      blockRank f a b T U=freeRank (uniformRank n1) (uniformRank n2) U := by
  intro U
  have hfull : n1=uniformRank n1 (⊤:Submodule F (E1→F)) := by
    change n1=min n1 (finrank F (⊤:Submodule F (E1→F)))
    rw [finrank_top,Module.finrank_fintype_fun_eq_card,min_eq_left hfull1]
  apply le_antisymm
    (blockRank_le_free f a b (uniformRank n1) (uniformRank n2) h1 h2 hfull U T)
  obtain ⟨T',hT'⟩:=blockRank_attains_free f a b (uniformRank n1) (uniformRank n2) h1 h2 hfull U
  rw [←hT']
  change finrank K (semilinearImage (blockSemilinear f a b T') U)≤
    finrank K (semilinearImage (blockSemilinear f a b T) U)
  apply full_rank_test _ _ (n1+n2)
  · exact uniform_block_full f a b T' h1 h2 hfull1 hfull2
  · intro W hW
    change blockRank f a b T' W=n1+n2 at hW
    have hle:=blockRank_le_free f a b (uniformRank n1) (uniformRank n2) h1 h2 hfull W T'
    have hle2:=uniform_rank_top f a b h1 h2 hfull1 hfull2 W
    have heq:freeRank (uniformRank n1) (uniformRank n2) W=n1+n2 := by omega
    exact full_test_of_evasive f a b T h1 h2 hfull1 hfull2 he W heq

include h1 h2 hfull1 hfull2 in
theorem uniform_evasive_necessary
    (hr:∀U:Submodule F ((E1→F)×(E2→F)),
      blockRank f a b T U=freeRank (uniformRank n1) (uniformRank n2) U) :
    EvasivePreimage f a b T := by
  intro H hH hE
  let U:=H.comap (blockSemilinear f a b T)
  let P:=semilinearImage (factorSemilinear f a) (firstSlice U)
  have hP : P.map (LinearMap.inl K (Fin n1→K) (Fin n2→K))≤H := by
    change (span K (factorSemilinear f a '' (firstSlice U:Set _))).map _ ≤ H
    rw [Submodule.map_span]
    apply span_le.mpr
    rintro _ ⟨x,⟨v,hv,rfl⟩,rfl⟩
    have hv' : (v,(0:E2→F))∈H.comap (blockSemilinear f a b T):=hv
    change blockSemilinear f a b T (v,0)∈H at hv'
    change (factorSemilinear f a v+factorSemilinear f T 0,factorSemilinear f b 0)∈H at hv'
    simp only [map_zero,add_zero] at hv'
    exact hv'
  have hsmall:finrank F (firstSlice U)<n1 := by
    by_contra! h
    have htop:P=⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [Module.finrank_fin_fun]
      change representedRank f a (firstSlice U)=n1
      rw [h1]
      exact min_eq_left h
    rw [htop,Submodule.map_top] at hP
    apply hE
    simpa [leftAmbient,LinearMap.range_inl] using hP
  have hdim:=slice_dim_add_projection U
  by_contra! hlarge
  change n1+n2≤finrank F U at hlarge
  have hbig: n2≤finrank F (secondProjection U) := by omega
  have hfree:freeRank (uniformRank n1) (uniformRank n2) U=n1+n2 := by
    unfold freeRank uniformRank dim
    rw [finrank_top,Module.finrank_fintype_fun_eq_card,min_eq_left hfull1,
      min_eq_right (Nat.le_of_lt hsmall),min_eq_left hbig,
      min_eq_left (show n1-finrank F (firstSlice U)≤finrank F (secondProjection U)-n2 from by omega)]
    omega
  have hspan : semilinearImage (blockSemilinear f a b T) U≤H := by
    apply span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact hx
  have hle:=Submodule.finrank_mono hspan
  change blockRank f a b T U≤finrank K H at hle
  rw [hr,hfree] at hle
  omega

include h1 h2 hfull1 hfull2 in
theorem uniform_evasive_iff [Finite F] :
    EvasivePreimage f a b T ↔
      ∀U:Submodule F ((E1→F)×(E2→F)),
        blockRank f a b T U=freeRank (uniformRank n1) (uniformRank n2) U :=
  ⟨uniform_evasive_sufficient f a b T h1 h2 hfull1 hfull2,
    uniform_evasive_necessary f a b T h1 h2 hfull1 hfull2⟩

#print axioms uniform_evasive_iff
end
end QFreeProduct
