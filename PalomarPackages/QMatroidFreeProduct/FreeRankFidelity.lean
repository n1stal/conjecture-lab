module
public import ImageSpan
public import QCyclicReconstruction
@[expose] public section
namespace QFreeProduct
noncomputable section
set_option linter.unusedSectionVars false
open Set Submodule Module Matrix QMatroidConnectivity
universe u
variable {F K:Type u} {V W:Type*}[Field F][Field K]
variable [AddCommGroup V][Module F V][AddCommGroup W][Module K W]
variable [FiniteDimensional F V][FiniteDimensional K W]

def semilinearImage {f:F→+*K} (L:V→ₛₗ[f]W)(A:Submodule F V):Submodule K W :=
  span K (L '' (A:Set V))

theorem semilinearImage_mono {f:F→+*K}(L:V→ₛₗ[f]W) : Monotone (semilinearImage L) := by
  intro A B hAB
  exact span_mono (Set.image_mono hAB)

theorem semilinearImage_sup {f:F→+*K}(L:V→ₛₗ[f]W)(A B:Submodule F V):
    semilinearImage L (A⊔B)=semilinearImage L A⊔semilinearImage L B := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp hx
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨L a,subset_span ⟨a,ha,rfl⟩,L b,subset_span ⟨b,hb,rfl⟩,rfl⟩
  · exact sup_le (semilinearImage_mono L le_sup_left) (semilinearImage_mono L le_sup_right)

theorem semilinearImage_inf_le {f:F→+*K}(L:V→ₛₗ[f]W)(A B:Submodule F V):
    semilinearImage L (A⊓B)≤semilinearImage L A⊓semilinearImage L B :=
  le_inf (semilinearImage_mono L inf_le_left) (semilinearImage_mono L inf_le_right)

theorem semilinearImage_dim_le {f:F→+*K}(L:V→ₛₗ[f]W)(A:Submodule F V):
    dim (semilinearImage L A)≤dim A := by
  classical
  let b:=Module.finBasis F A
  let v:Fin (dim A)→V:=fun i=>(b i).val
  have hv:span F (Set.range v)=A := by
    apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact (b j).property
    · intro x hx
      let a:A:=⟨x,hx⟩
      have h : ∑ j:Fin (dim A), (b.repr a j) • v j=x := by
        have hh:=congrArg A.subtype (b.sum_repr a)
        rw [map_sum] at hh
        simp only [map_smul] at hh
        exact hh
      rw [←h]
      exact Submodule.sum_mem _ (fun j _=>smul_mem _ _ (subset_span ⟨j,rfl⟩))
  unfold semilinearImage
  rw [←hv,semilinear_span_image,←Set.range_comp]
  rw [hv]
  simpa [Set.finrank] using (finrank_range_le_card (R:=K) (L ∘ v))

/-- The actual rank function induced by any semilinear map satisfies the three
q-matroid rank axioms. -/
theorem semilinear_qrank {f:F→+*K}(L:V→ₛₗ[f]W) :
    QRank (fun A=>dim (semilinearImage L A)) := by
  refine ⟨semilinearImage_dim_le L,?_,?_⟩
  · intro A B hAB
    exact Submodule.finrank_mono (semilinearImage_mono L hAB)
  · intro A B
    have h:=Submodule.finrank_sup_add_finrank_inf_eq (semilinearImage L A) (semilinearImage L B)
    have h2:=Submodule.finrank_mono (semilinearImage_inf_le L A B)
    rw [semilinearImage_sup L A B]
    unfold dim at *
    omega

variable {E1 E2:Type*}[Fintype E1][DecidableEq E1][Fintype E2][DecidableEq E2]
variable {r1 r2:ℕ}

theorem blockRank_qrank (f:F→+*K)(a:E1→Fin r1→K)(b:E2→Fin r2→K)(T:E2→Fin r1→K):
    QRank (blockRank f a b T) := semilinear_qrank (blockSemilinear f a b T)

#print axioms blockRank_qrank
end
end QFreeProduct
