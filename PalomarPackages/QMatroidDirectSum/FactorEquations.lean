module
public import DirectCriterion
@[expose] public section
namespace QDirectSum
noncomputable section
open Set Submodule Module Matrix QMatroidConnectivity QFreeProduct
set_option linter.unusedSectionVars false
universe u
variable {F K:Type u}[hFieldF:Field F][hFieldK:Field K] {V:Type*}
variable [hAddV:AddCommGroup V][hModuleFV:Module F V][hDimFV:FiniteDimensional F V][hFiniteV:Fintype V]
variable {f:F→+*K} {n:ℕ}

theorem full_bases_imply_lower {r s:Submodule F V→ℕ}(hr:QRank r)(hs:QRank s)
    (hfull:∀B:Submodule F V,dim B = r ⊤ → r B = dim B → s B = dim B):
    ∀U,r U≤s U := by
  intro U
  obtain ⟨A,hAU,hA,hdA⟩:=exists_independent_basis hr U
  obtain ⟨B,hAB,_,hB,hdB⟩:=independent_extension hr (U:=⊤) le_top hA
  have hh:=hfull B hdB hB
  have hinc:=FulcherCoord.rank_dim_increment hs hAB
  have hm:=hs.monotone hAU
  omega

theorem exists_fin_tuple (U:Submodule F V)(h:dim U=n):
    ∃v:Fin n→V,span F (range v)=U := by
  subst n
  let b:=Module.finBasis F U
  let v:Fin (dim U)→V:=fun i=>(b i).val
  refine ⟨v,le_antisymm ?_ ?_⟩
  · apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact (b j).property
  · intro x hx
    let y:U:=⟨x,hx⟩
    have h:∑j:Fin (dim U),(b.repr y j) • v j=x := by
      have hh:=congrArg U.subtype (b.sum_repr y)
      rw [map_sum] at hh
      simp only [map_smul] at hh
      exact hh
    rw [←h]
    exact Submodule.sum_mem _ (fun j _=>smul_mem _ _ (subset_span ⟨j,rfl⟩))

def factorTestMatrix (A:V→ₛₗ[f](Fin n→K))(v:Fin n→V):Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j=>A (v i) j

theorem factor_det_rank (A:V→ₛₗ[f](Fin n→K))(v:Fin n→V):
    (factorTestMatrix A v).det≠0 ↔ dim (semilinearImage A (span F (range v)))=n := by
  let u : Fin n→Fin n→K:=A∘v
  have h:(factorTestMatrix A v).det≠0↔LinearIndependent K u:=by
    rw [←isUnit_iff_ne_zero,←Matrix.isUnit_iff_isUnit_det]
    exact Matrix.linearIndependent_row_iff_isUnit.symm
  rw [h,linearIndependent_iff_card_eq_finrank_span]
  unfold Set.finrank semilinearImage
  rw [semilinear_span_image,←Set.range_comp]
  simp [u,dim,eq_comm]

/-- Literal finite determinant equations for the representation set of the
individual factor. This makes the signature computable from that factor's
rank function alone, without constructing its direct sum. -/
theorem factor_equations_iff (r:Submodule F V→ℕ)(hr:QRank r)
    (A:V→ₛₗ[f](Fin (r ⊤)→K)):
    (∀v:Fin (r ⊤)→V,(factorTestMatrix A v).det≠0 ↔ r (span F (range v))=r ⊤) ↔
    (∀U,dim (semilinearImage A U)=r U) := by
  constructor
  · intro h
    let s:Submodule F V→ℕ:=fun U=>dim (semilinearImage A U)
    have hs:QRank s:=semilinear_qrank A
    have htop:s ⊤=r ⊤:=by
      apply le_antisymm
      · have h0:=Submodule.finrank_le (semilinearImage A ⊤)
        simpa [s,dim] using h0
      · obtain ⟨B,hBT,hB,hBd⟩:=exists_independent_basis hr ⊤
        obtain ⟨v,hv⟩:=exists_fin_tuple B hBd
        have hdet: (factorTestMatrix A v).det≠0 := (h v).mpr (by rw [hv,hB,hBd])
        have hRank: s B=r ⊤:=by
          have hh: s (span F (range v))=r ⊤:=(factor_det_rank A v).mp hdet
          rwa [hv] at hh
        exact hRank.symm.le.trans (hs.monotone hBT)
    have h1:∀B:Submodule F V,dim B = r ⊤ → r B = dim B → s B = dim B:=by
      intro B hBd hB
      obtain ⟨v,hv⟩:=exists_fin_tuple B hBd
      have hdet: (factorTestMatrix A v).det≠0 := (h v).mpr (by rw [hv,hB,hBd])
      have hh: s (span F (range v))=r ⊤:=(factor_det_rank A v).mp hdet
      rwa [hv,←hBd] at hh
    have h2:∀B:Submodule F V,dim B = s ⊤ → s B = dim B → r B = dim B:=by
      intro B hBd hB
      rw [htop] at hBd
      obtain ⟨v,hv⟩:=exists_fin_tuple B hBd
      have hdet: (factorTestMatrix A v).det≠0 := (factor_det_rank A v).mpr (by
        change s (span F (range v))=r ⊤
        rw [hv,hB,hBd])
      have hh: r (span F (range v))=r ⊤:=(h v).mp hdet
      rwa [hv,←hBd] at hh
    intro U
    exact le_antisymm (full_bases_imply_lower hs hr h2 U) (full_bases_imply_lower hr hs h1 U)
  · intro h v
    rw [factor_det_rank,h]

/-- The exact factor feature set is specified by the finite determinant
equations and inequations of the factor alone. -/
theorem factorFeatures_finite_equations (r:Submodule F V→ℕ)(hr:QRank r):
    factorFeatures f r = {x:RowFeature K V (r ⊤) |
      ∃A:V→ₛₗ[f](Fin (r ⊤)→K),
        (∀v:Fin (r ⊤)→V,(factorTestMatrix A v).det≠0↔r (span F (range v))=r ⊤) ∧
        x=rowFeature A} := by
  ext x
  constructor <;> rintro ⟨A,h,rfl⟩
  · exact ⟨A,(factor_equations_iff r hr A).mpr h,rfl⟩
  · exact ⟨A,(factor_equations_iff r hr A).mp h,rfl⟩

#print axioms factorFeatures_finite_equations
end
end QDirectSum
