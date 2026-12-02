module
public import LinearComponents
public import Mathlib.Order.Preorder.Finite
@[expose] public section
namespace QDirectSum
noncomputable section
open Set Submodule Module
set_option linter.unusedSectionVars false
variable {K V:Type*}[hFieldK:Field K][hAddV:AddCommGroup V][hModuleKV:Module K V][hDimKV:FiniteDimensional K V]

def ReducedComponentCover (X:Set V)(C:Finset (Submodule K V)):Prop :=
  LinearComponentCover X C ∧ ∀L∈C,∀M∈C,L≤M→M≤L

theorem finite_reduced_component_cover (X:Set V):
    ∃C:Finset (Submodule K V),ReducedComponentCover X C := by
  classical
  obtain ⟨C,hC⟩:=finite_linear_component_cover (K:=K) X
  let D:=C.filter (fun L=>∀M∈C,L≤M→M≤L)
  refine ⟨D,⟨?_,?_⟩,?_⟩
  · intro L hL
    exact hC.1 L (Finset.mem_filter.mp hL).1
  · intro x hx
    obtain ⟨L,hL,hxL⟩:=hC.2 x hx
    let E:=C.filter (L≤·)
    have hn:E.Nonempty:=⟨L,Finset.mem_filter.mpr ⟨hL,le_rfl⟩⟩
    obtain ⟨M,hM⟩:=Finset.exists_maximal hn
    have hM':M∈C ∧ L≤M:=Finset.mem_filter.mp hM.1
    refine ⟨M,Finset.mem_filter.mpr ⟨hM'.1,?_⟩,hM'.2 hxL⟩
    intro Z hZ hMZ
    exact hM.2 (Finset.mem_filter.mpr ⟨hZ,hM'.2.trans hMZ⟩) hMZ
  · intro L hL M hM hLM
    exact (Finset.mem_filter.mp hL).2 M (Finset.mem_filter.mp hM).1 hLM

theorem reduced_component_cover_unique {X:Set V}{C D:Finset (Submodule K V)}
    (hC:ReducedComponentCover X C)(hD:ReducedComponentCover X D):C=D := by
  classical
  have hsub : ∀(C D:Finset (Submodule K V)),ReducedComponentCover X C→
      ReducedComponentCover X D→C⊆D := by
    intro C D hC hD L hL
    obtain ⟨hLs,hLr⟩:=hC.1.1 L hL
    obtain ⟨M,hM,hLM⟩:=rich_hull_contained hLr inter_subset_left D hD.1.2
    rw [hLs] at hLM
    obtain ⟨hMs,hMr⟩:=hD.1.1 M hM
    obtain ⟨N,hN,hMN⟩:=rich_hull_contained hMr inter_subset_left C hC.1.2
    rw [hMs] at hMN
    have hNL:=hC.2 L hL N hN (hLM.trans hMN)
    have he:L=M:=le_antisymm hLM (hMN.trans hNL)
    simpa only [he] using hM
  exact Finset.Subset.antisymm (hsub C D hC hD) (hsub D C hD hC)

/-- Intrinsic maximal linear hull components, uniquely determined by X. -/
def linearComponents (X:Set V):Finset (Submodule K V):=
  Classical.choose (finite_reduced_component_cover (K:=K) X)

theorem linearComponents_spec (X:Set V):ReducedComponentCover X (linearComponents (K:=K) X):=
  Classical.choose_spec (finite_reduced_component_cover (K:=K) X)

#print axioms reduced_component_cover_unique
end
end QDirectSum
