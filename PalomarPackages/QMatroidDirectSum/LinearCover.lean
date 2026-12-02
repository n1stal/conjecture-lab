module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Finset.Union
@[expose] public section
namespace QDirectSum
noncomputable section
open Set Submodule Module
set_option linter.unusedSectionVars false
variable {K V : Type*}[hFieldK:Field K][hAddV:AddCommGroup V][hModuleKV:Module K V][hDimKV:FiniteDimensional K V]

/-- A subset is linearly rich if finitely many linear functionals that each
take a nonzero value on it can take nonzero values simultaneously. -/
def LinearlyRich (X:Set V):Prop :=
  ∀ L:Finset (V→ₗ[K]K), (∀ l∈L,∃ x∈X,l x≠0) → ∃ x∈X,∀ l∈L,l x≠0

theorem rich_nonempty {X:Set V}(h:LinearlyRich (K:=K) X):X.Nonempty := by
  obtain ⟨x,hx,_⟩:=h ∅ (by simp)
  exact ⟨x,hx⟩

theorem rich_avoid_family {X:Set V}(h:LinearlyRich (K:=K) X)
    {I:Type*}[Fintype I](l:I→V→ₗ[K]K)
    (hn:∀i,∃x∈X,l i x≠0): ∃x∈X,∀i,l i x≠0 := by
  classical
  obtain ⟨x,hx,hx'⟩:=h (Finset.univ.image l) (by
    intro f hf
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hf
    exact hn i)
  exact ⟨x,hx,fun i=>hx' (l i) (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩

theorem span_slice_lt {X:Set V}(l:V→ₗ[K]K)(h:∃x∈X,l x≠0):
    span K (X∩ {x|l x=0}) < span K X := by
  have hs:span K (X∩{x|l x=0})≤span K X := span_mono inter_subset_left
  refine lt_of_le_of_ne hs ?_
  intro he
  obtain ⟨x,hx,hn⟩:=h
  have hk:span K (X∩{x|l x=0})≤l.ker:=span_le.mpr (fun y hy=>hy.2)
  exact hn (hk (he.symm ▸ subset_span hx))

/-- Finite-dimensional recursion decomposes an arbitrary subset into finitely
many linearly rich pieces; no finiteness assumption on X or field. -/
theorem finite_rich_cover (X:Set V):
    ∃ T:Finset (Set V), (∀ Y∈T,Y⊆X ∧ LinearlyRich (K:=K) Y) ∧
      (∀ x∈X,∃Y∈T,x∈Y) := by
  classical
  generalize hd:finrank K (span K X)=d
  induction d using Nat.strong_induction_on generalizing X with
  | ind d ih =>
    by_cases hR:LinearlyRich (K:=K) X
    · exact ⟨{X},by simp [hR],by intro x hx; exact ⟨X,by simp,hx⟩⟩
    unfold LinearlyRich at hR
    push Not at hR
    obtain ⟨L,hL,hbad⟩:=hR
    let slice : (V→ₗ[K]K)→Set V :=fun l=>X∩{x|l x=0}
    have hcover : ∀x∈X,∃l∈L,x∈slice l := by
      intro x hx
      obtain ⟨l,hl,hzero⟩:=hbad x hx
      exact ⟨l,hl,hx,hzero⟩
    have hrec : ∀l∈L,∃ T:Finset (Set V),
        (∀Y∈T,Y⊆slice l ∧ LinearlyRich (K:=K) Y) ∧
        (∀x∈slice l,∃Y∈T,x∈Y) := by
      intro l hl
      have hlt:=Submodule.finrank_lt_finrank_of_lt (span_slice_lt l (hL l hl))
      rw [hd] at hlt
      exact ih _ hlt (slice l) rfl
    choose T hT using hrec
    let A : Finset (Set V) := L.attach.biUnion (fun l=>T l.val l.property)
    refine ⟨A,?_,?_⟩
    · intro Y hY
      obtain ⟨l,_,hlY⟩:=Finset.mem_biUnion.mp hY
      obtain ⟨hy,hr⟩:=(hT l.val l.property).1 Y hlY
      exact ⟨hy.trans inter_subset_left,hr⟩
    · intro x hx
      obtain ⟨l,hl,hxl⟩:=hcover x hx
      obtain ⟨Y,hY,hxy⟩:=(hT l hl).2 x hxl
      exact ⟨Y,Finset.mem_biUnion.mpr ⟨⟨l,hl⟩,Finset.mem_attach _ _,hY⟩,hxy⟩

#print axioms finite_rich_cover
end
end QDirectSum
