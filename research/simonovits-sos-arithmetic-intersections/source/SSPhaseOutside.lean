module
public import SSPhaseOutsideNum
public import SSPhaseTwoArms
public import SSPhaseLarge
public import SSPhaseLower

@[expose] public section
namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

theorem phase_small_excess :
    ∃ N : ℕ, ∀ n≥N,∀ k : ℕ, 2≤k → k<n → 100*(k-1)≤17*(n-1) →
    ∀ F : Finset (Finset ℕ), IsExtremalK k n F →
      (n-k+2)/2*((n-k+3)/2)<F.card := by
  refine ⟨100000,?_⟩
  intro n hn k hk hkn hcut F hF
  have hl:=phase_two_lower hk hkn.le (by omega) hF
  have he : n-1-(k-1)=n-k := by omega
  rw [he] at hl
  exact phase_outside_small_numeric hn (by omega : n-1+1=n)
    (by omega : (k-1)+(n-k)=n-1) hcut hl

theorem phase_large_interval :
    ∃ N : ℕ,∀ n≥N,∀ k : ℕ, 2≤k → k<n → 18*(n-1)≤100*(k-1) →
    ∀ F : Finset (Finset ℕ), IsExtremalK k n F → ∀ S∈F,HasStep S 1 := by
  classical
  obtain ⟨N,hN⟩:=phase_large_steps_excluded
  refine ⟨max N 100000,?_⟩
  intro n hn k hk hkn hcut F hF
  have hn0:= (le_max_right N 100000).trans hn
  have hdir:=hN n ((le_max_left N 100000).trans hn) k hk hkn (by omega) F hF
  have hbig:=extremal_card_two hk hkn hF
  have hbal1:=balanced_interval_lower hk hkn.le hF
  have hbal : (n-k)^2≤4*F.card :=
    (phase_balance_squares (n-k)).1.trans (Nat.mul_le_mul_left 4 hbal1)
  intro S hS
  by_contra hh
  have hS2 : S∈apDir F 2 := mem_filter.mpr ⟨hS,(hdir S hS).resolve_left hh⟩
  have he:(apDir F 2).Nonempty := ⟨S,hS2⟩
  have hspan0:=phase_step_span_cap hk hbig hF.1 he
  have hspan : 2*(k-1)≤n-1 := by simpa only [Nat.mul_comm] using hspan0
  by_cases h1:(apDir F 1).Nonempty
  · have hcover:F⊆apDir F 1∪apDir F 2 := by
      intro T hT
      rcases hdir T hT with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨hT,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hT,h⟩)
    have hcard:= (card_le_card hcover).trans (card_union_le _ _)
    have hu:=two_mixed_bound hF.1 hk hbig h1 he
    have hu' : 16*F.card+3*(n-1-3*(k-1))^2≤8*(n-1-2*(k-1))^2+100*n := by omega
    exact phase_outside_large_numeric hn0 (by omega : n-1+1=n)
      (by omega : (k-1)+(n-k)=n-1) hcut hspan hbal hu'
  · have hall : F⊆apDir F 2 := by
      intro T hT
      rcases hdir T hT with h|h
      · exact False.elim (h1 ⟨T,mem_filter.mpr ⟨hT,h⟩⟩)
      · exact mem_filter.mpr ⟨hT,h⟩
    have hcard:=card_le_card hall
    have ht:=phase_class_upper (d:=2) (D:=2) hk hbig hF.1 (by omega)
      (by decide) (by decide) le_rfl he
    rw [Nat.mul_comm (k-1) 2] at ht
    have hu' : 8*F.card≤(n-1-2*(k-1))^2+512*n := by omega
    exact phase_outside_two_only hn0 (by omega : n-1+1=n)
      (by omega : (k-1)+(n-k)=n-1) hspan hbal hu'

end SimonovitsSos
#print axioms SimonovitsSos.phase_small_excess
#print axioms SimonovitsSos.phase_large_interval
