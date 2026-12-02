module
public import CycleRepBound
public import SourceGraph
@[expose] public section
namespace GammaDelta
noncomputable section

/-- New universal cardinality obstruction for the literal source class,
including arbitrary finite multigraphs and arbitrary twists. -/
theorem gamma_graphic_cardinality_necessity (Γ K:Type*) [hΓ:AddCommGroup Γ] [hFΓ:Fintype Γ]
    [hK:Field K] [hFK:Fintype K] (h:allGammaGraphicRepresentable Γ K) :
    Fintype.card Γ≤Fintype.card K+1 := by
  apply group_card_bound
  intro n g
  exact allGamma_cycle h g g.injective

/-- The missing implication of Kim–Lee–Oum Conjecture 1.9: within the
elementary abelian/same-characteristic field types already identified by
their Theorem 1.7, universal representability forces k≤ell. -/
theorem kim_lee_oum_conj19_missing_necessity (Γ K:Type*) [hΓ:AddCommGroup Γ] [hFΓ:Fintype Γ]
    [hK:Field K] [hFK:Fintype K] (p k ell:ℕ) (hp:2≤p) (hell:1≤ell)
    (hΓ:Fintype.card Γ=p^k) (hK:Fintype.card K=p^ell)
    (h:allGammaGraphicRepresentable Γ K) : k≤ell := by
  apply powers_bound hp hell
  rw [←hΓ,←hK]
  exact gamma_graphic_cardinality_necessity Γ K h

#print axioms gamma_graphic_cardinality_necessity
#print axioms kim_lee_oum_conj19_missing_necessity
end
end GammaDelta
