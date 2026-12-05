module
public import SSExtBase
@[expose] public section
namespace SimonovitsSos
open Finset
open scoped Classical

/-- The extremality notion is nonvacuous on each finite interval, even at small n. -/
theorem exists_extremal_k (k n : ℕ) : ∃ F : Finset (Finset ℕ), IsExtremalK k n F := by
  classical
  let D := ((Icc 1 n).powerset.powerset).filter (AdmissibleK k n)
  have he : AdmissibleK k n ∅ := by
    refine ⟨⟨Finset.empty_subset _,?_⟩,?_⟩ <;> simp
  have hne : D.Nonempty := by
    refine ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),he⟩⟩
  obtain ⟨F,hF,hmax⟩:=D.exists_max_image Finset.card hne
  refine ⟨F,(mem_filter.mp hF).2,?_⟩
  intro G hG
  exact hmax G (mem_filter.mpr ⟨mem_powerset.mpr hG.1.1,hG⟩)

/-- Exact target: every extremizer, all sufficiently large n for each fixed positive
minimum k≥2; no clique size, step pattern, concentration, or auxiliary estimate assumed. -/
def SimonovitsSosExtremizerPurity : Prop :=
  ∀ k : ℕ, 2≤k → ∃ N : ℕ, ∀ n≥N, ∀ F : Finset (Finset ℕ),
    IsExtremalK k n F → ∀ S∈F, IsProg S

theorem extremizer_purity_attained (h : SimonovitsSosExtremizerPurity) :
    ∀ k : ℕ, 2≤k → ∃ N : ℕ, ∀ n≥N, ∃ F : Finset (Finset ℕ),
      IsExtremalK k n F ∧ ∀ S∈F, IsProg S := by
  intro k hk
  obtain ⟨N,hN⟩:=h k hk
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨F,hF⟩:=exists_extremal_k k n
  exact ⟨F,hF,hN n hn F hF⟩
end SimonovitsSos
