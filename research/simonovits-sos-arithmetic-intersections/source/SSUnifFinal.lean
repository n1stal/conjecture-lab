module
public import SSUnifSparse
public import SSUnifDense
public import SSUnifMiddleFrame
public import SSUnifMiddleTickets
public import SSUnifSaturation

@[expose] public section
namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

/-- A single ambient ground-size threshold works simultaneously for every
nonvacuous minimum intersection cardinality k, including k varying with n. -/
theorem uniform_extremizer_purity :
    ∃ N : ℕ, ∀ n≥N, ∀ k : ℕ, 2≤k → k<n → ∀ F : Finset (Finset ℕ),
      IsExtremalK k n F → ∀ S∈F,IsProg S := by
  obtain ⟨B,_,hB⟩:=uniform_deficit_all
  obtain ⟨G,N0,hS⟩:=sublinear_purity B
  obtain ⟨N1,hM⟩:=middle_unit_mass G
  obtain ⟨N2,hT⟩:=middle_frame_purity 1024 G
  refine ⟨max 4096 (max N0 (max N1 N2)),?_⟩
  intro n hn k hk hkn F hF
  have hn' : 4096≤n ∧ N0≤n ∧ N1≤n ∧ N2≤n := by omega
  by_cases hD : n+1<2*k
  · exact extremizer_pure_dense hk hkn hD hF
  by_cases hscale : G≤n/(k-1)
  · obtain ⟨hbig,hdef⟩:=hB k n F hk hkn hF
    exact hS k n F hk hkn hn'.2.1 hscale hbig hF hdef
  have hG : n/(k-1)≤G := by omega
  have hm := hM k n F hk hkn (by omega) hn'.2.2.1 hG hF
  obtain ⟨u,v,hu,huv,hvn,hu',hv',hf⟩:=middle_actual_frame hF.1 hk hn'.1 hm
  exact hT k n F hn'.2.2.2 hk hkn hG hF u v hf hu' hv'

theorem uniform_attained_by_progressions :
    ∃ N : ℕ, ∀ n≥N, ∀ k : ℕ, 2≤k → k<n → ∃ F : Finset (Finset ℕ),
      IsExtremalK k n F ∧ ∀ S∈F,IsProg S := by
  obtain ⟨N,H⟩:=uniform_extremizer_purity
  refine ⟨N,?_⟩
  intro n hn k hk hkn
  obtain ⟨F,hF⟩:=exists_extremal_k k n
  exact ⟨F,hF,H n hn k hk hkn F hF⟩

#print axioms uniform_extremizer_purity
#print axioms uniform_attained_by_progressions
end SimonovitsSos
