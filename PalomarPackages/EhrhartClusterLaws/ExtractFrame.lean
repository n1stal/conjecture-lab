module
public import ModeledCounts
@[expose] public section
open Set Matrix Module Finset MeasureTheory Filter Topology
namespace EhrhartCluster
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {M:Submodule ℤ (ι→ℤ)}{r:ℕ}
variable (s:Basis.SmithNormalForm M ι r)
theorem free_nonempty_of_growth (G:ℕ→AddSubgroup (UnitAddTorus ι)) [∀n,Fintype (G n)]
    (inM:∀ᶠ n in atTop,G n≤annihilator M)(grow:Tendsto (fun n=>Nat.card (G n)) atTop atTop):
    Nonempty (freeIndex s):=by
  classical
  by_contra h
  have _:IsEmpty (freeIndex s):=not_nonempty_iff.mp h
  have _:Finite (UnitAddTorus (freeIndex s)):=Finite.of_subsingleton
  let _:Finite (annihilator M):=Finite.of_equiv _ (mixedEquiv s).toEquiv
  let _:Fintype (annihilator M):=Fintype.ofFinite _
  obtain ⟨n,hn,hh⟩:=(inM.and (grow.eventually_gt_atTop (Nat.card (annihilator M)))).exists
  have le:=Fintype.card_le_of_injective (fun x:G n=>(⟨x.val,hn x.property⟩:annihilator M))
    (fun x y eq=>Subtype.ext (congrArg (fun w:annihilator M=>w.val) eq))
  exact (not_lt_of_ge (by simpa only [Nat.card_eq_fintype_card] using le)) hh
theorem extract_grid_frame {d:ℕ}(A:ℕ→Matrix (Fin d) (Fin d) ℤ)(ns:∀n,(A n).det≠0)
    (grow:Tendsto (fun n=>(A n).det.natAbs) atTop atTop):
    ∃σ:ℕ→ℕ,StrictMono σ ∧ ∃M:Submodule ℤ (Fin d→ℤ),∃r:ℕ,∃s:Basis.SmithNormalForm M (Fin d) r,
    Nonempty (freeIndex s) ∧ ∃f:∀n,Fintype (grids (A ∘ σ) n),@GridFrame (Fin d) _ _ M r s (A ∘ σ) f:=by
  classical
  let (n:ℕ):Finite (annihilator (rowLattice (A n))):=ann_row_finite _ (ns n)
  let fs:(n:ℕ)→Fintype (annihilator (rowLattice (A n))):=fun _=>Fintype.ofFinite _
  obtain ⟨σ,hσ,M,r,s,contains,tests⟩:=mixed_lattice_subsequence (fun n=>rowLattice (A n))
  have g:Tendsto (fun n=>Nat.card (annihilator (rowLattice (A (σ n))))) atTop atTop:=by
    simp only [torus_card_det _ (ns _)]
    exact grow.comp hσ.tendsto_atTop
  let ff:(n:ℕ)→Fintype (grids (A ∘ σ) n):=fun n=>fs (σ n)
  exact ⟨σ,hσ,M,r,s,free_nonempty_of_growth s (fun n=>annihilator (rowLattice (A (σ n)))) contains g,ff,
    ⟨fun n=>ns (σ n),contains,tests⟩⟩
#print axioms extract_grid_frame
end EhrhartCluster
