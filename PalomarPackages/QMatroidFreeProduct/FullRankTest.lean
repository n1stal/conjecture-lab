module
public import FreeRankFidelity
@[expose] public section
namespace QFreeProduct
noncomputable section
open Set Submodule Module LinearMap QMatroidConnectivity
set_option linter.unusedSectionVars false
universe u
variable {F K:Type u}[Field F][Field K]
variable {V W:Type*}[AddCommGroup V][Module F V][Module.Finite F V]
variable [Finite V]
variable [AddCommGroup W][Module K W][Module.Finite K W]
variable {f:F→+*K}

theorem semilinear_indep_span_rank (G:V→ₛₗ[f]W)(S:Set V)[Fintype S]
    (h:LinearIndepOn K G S):
    finrank K (semilinearImage G (span F S))=Fintype.card S := by
  unfold semilinearImage
  rw [semilinear_span_image]
  have he:range (fun x:S=>G x.val)=G '' S := by ext y; simp
  rw [←he]
  exact finrank_span_eq_card h

/-- If every subspace of full represented rank for G has full represented
rank for L, then L has at least as much rank as G on every subspace. -/
theorem full_rank_test (G L:V→ₛₗ[f]W)(k:ℕ)
    (hG:finrank K (semilinearImage G ⊤)=k)
    (hL:∀U:Submodule F V,finrank K (semilinearImage G U)=k→
      finrank K (semilinearImage L U)=k) (U:Submodule F V) :
    finrank K (semilinearImage G U)≤finrank K (semilinearImage L U) := by
  classical
  obtain ⟨S,hSU,_,hspan,hS⟩:=exists_linearIndepOn_extension
    (linearIndepOn_empty K G) (Set.empty_subset (U:Set V))
  obtain ⟨R,_,hSR,hspanR,hR⟩:=exists_linearIndepOn_extension hS (Set.subset_univ S)
  let : Fintype S:=Fintype.ofFinite S
  let : Fintype R:=Fintype.ofFinite R
  have hspanS:span K (G '' S)=semilinearImage G U := by
    apply le_antisymm (span_mono (image_mono hSU))
    exact span_le.mpr hspan
  have hspanR':span K (G '' R)=semilinearImage G ⊤ := by
    apply le_antisymm (span_mono (image_mono (Set.subset_univ R)))
    apply span_le.mpr
    exact hspanR
  have hRs:=semilinear_indep_span_rank G R hR
  have hSrank:=semilinear_indep_span_rank G S hS
  have heR:semilinearImage G (span F R)=span K (G '' R):=semilinear_span_image f G R
  have heS:semilinearImage G (span F S)=span K (G '' S):=semilinear_span_image f G S
  rw [heR,hspanR',hG] at hRs
  rw [heS,hspanS] at hSrank
  have hRrank:finrank K (semilinearImage G (span F R))=k := by rw [heR,hspanR',hG]
  have hLrank:=hL (span F R) hRrank
  have hLI:LinearIndepOn K L R := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    have hRange:range (fun x:R=>L x.val)=L '' R := by ext y; simp
    rw [hRange]
    change Fintype.card R = finrank K (span K (L '' R))
    rw [←semilinear_span_image f L R]
    exact hRs.symm.trans hLrank.symm
  have hSL:LinearIndepOn K L S := hLI.mono hSR
  have hSLrank:=semilinear_indep_span_rank L S hSL
  have hinc:span F S≤U := span_le.mpr hSU
  have hh:=Submodule.finrank_mono (semilinearImage_mono L hinc)
  omega

#print axioms full_rank_test
end
end QFreeProduct
