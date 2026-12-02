module
public import Rank
public import Valuation
@[expose] public section
namespace LM

/-- The explicit X-matroid is the unique greatest one in the weak order, so the
source's reverse dependency order has a unique minimal X-matroid. However, the
initial valuation is already terminal and is not submodular. -/
theorem liwski_mohammadi_conjecture_6_11_false :
    (∃ M : Matroid Ground, Greatest M) ∧
      (∃! M : Matroid Ground, fam M ∧ ∀ N : Matroid Ground, fam N →
        (∀ I : Set Ground, M.Indep I → N.Indep I) →
        (∀ I : Set Ground, N.Indep I → M.Indep I)) ∧
      (∃ v : Val, Initial v ∧ Terminal v) ∧
      (∃ v : Val, Refined v) ∧
      ∀ v, Refined v → ¬ Submod v := by
  refine ⟨⟨M,M_greatest⟩, ?_, ⟨g,initial_g,terminal_g⟩, ⟨g,refined_g⟩, ?_⟩
  · refine ⟨M, ⟨M_fam, fun N hn _ => M_greatest.2 N hn⟩, ?_⟩
    intro N hN
    apply Matroid.ext_indep (hN.1.1.trans M_ground.symm)
    intro I _
    exact ⟨M_greatest.2 N hN.1 I, hN.2 M M_fam (M_greatest.2 N hN.1) I⟩
  · intro v hv
    rw [refined_eq hv]
    exact g_not_submod
#print axioms liwski_mohammadi_conjecture_6_11_false
end LM
