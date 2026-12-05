module
public import SSGraphAssemble
public import SSGraphGridGeometry
public import SSGraphDiamond
public import SSGraphFewSizes

@[expose] public section
namespace SSGraphIntersections
open Finset
open scoped Classical

theorem diamond_embedding_count (n : ℕ) : Fintype.card (Fin 13 ↪ Vtx n)≤n^13 := by
  classical
  have h := Fintype.card_le_of_injective (fun e : Fin 13↪Vtx n => (e:Fin 13→Vtx n))
    Function.Embedding.coe_injective
  rw [Fintype.card_pi_const] at h
  simpa [Vtx] using h

/-- Explicit polynomial bound on actual square-grid intersection families.
The arbitrary grid size can vary from pair to pair. -/
theorem square_grid_explicit_bound {n : ℕ} (F : Finset (Graph n))
    (hF : FamilyOK GridTarget F) : F.card≤27*(n+1)^17 := by
  classical
  let R := F\highRows F 4
  let B := R.filter HasDiamond
  let S := R.filter fun G=>¬HasDiamond G
  have hhigh : (highRows F 4).card≤n^6 := by
    apply highRows_bound
    intro G hG H hH hne v
    obtain ⟨k,hk,e,hEmb⟩:=hF.2 G hG H hH hne
    exact grid_deg_bound hEmb v
  have hsmall : S.card≤(n+1)^6 := by
    apply grid_small_sizes_bound
    intro G hG H hH hne
    have hGF := (mem_sdiff.mp (mem_filter.mp hG).1).1
    have hHF := (mem_sdiff.mp (mem_filter.mp hH).1).1
    obtain ⟨k,hk,e,hEmb⟩:=hF.2 G hGF H hHF hne
    have hk4 : k≤4 := by
      by_contra hh
      obtain ⟨d,hd⟩:=diamond_contains_grid hEmb (by omega : 5≤k)
      exact (mem_filter.mp hG).2 ⟨d,diamond_mono inter_subset_left hd⟩
    have hc:=grid_edge_card (valid_inter (hF.1 G hGF)) hEmb hk
    rw [hc]
    have hcases : k=2 ∨ k=3 ∨ k=4 := by omega
    rcases hcases with rfl|rfl|rfl <;> decide
  have hkeys : ∀ G∈B,∃ d : Fin 13↪Vtx n,IsDiamond G d := by
    intro G hG
    exact (mem_filter.mp hG).2
  choose key hkey using hkeys
  let anchor : B→(Fin 13↪Vtx n) := fun G=>key G.1 G.2
  have hFib (d : Fin 13↪Vtx n) :
      Fintype.card {G : B // anchor G=d}≤(4*(n*n)+1)^2 := by
    let I := {G : B // anchor G=d}
    let x : I→Edge n→ℝ := fun G=>inc G.1.1
    let f : I→List (Vtx n) := fun G=>gridWord G.1.1 (d 0) (d 1)
    let g : I→List (Vtx n) := fun G=>gridWord G.1.1 (d 0) (d 2)
    have hinj : Function.Injective x := by
      intro G H he
      exact Subtype.ext (Subtype.ext (inc_injective he))
    have hGram : ∀ G H : I,G≠H→
        (∑ a,x G a*x H a)=2*quad 0 (lcp (f G) (f H)+lcp (g G) (g H)) := by
      intro G H hne
      have hne' : G.1.1≠H.1.1 := fun he=>hne (Subtype.ext (Subtype.ext he))
      have hGR : G.1.1∈R := (mem_filter.mp G.1.2).1
      have hHR : H.1.1∈R := (mem_filter.mp H.1.2).1
      have hGF : G.1.1∈F := (mem_sdiff.mp hGR).1
      have hHF : H.1.1∈F := (mem_sdiff.mp hHR).1
      obtain ⟨k,hk,e,hEmb⟩:=hF.2 _ hGF _ hHF hne'
      have hv := valid_inter (H:=H.1.1) (hF.1 _ hGF)
      have hda : IsDiamond G.1.1 d := by
        have hh:=hkey G.1.1 G.1.2
        change IsDiamond G.1.1 (anchor G.1) at hh
        rwa [G.2] at hh
      have hdb : IsDiamond H.1.1 d := by
        have hh:=hkey H.1.1 H.1.2
        change IsDiamond H.1.1 (anchor H.1) at hh
        rwa [H.2] at hh
      have hc := grid_anchor_card hv hEmb hk (graph_remaining_deg hGR)
        (graph_remaining_deg hHR) d (diamond_inter hda hdb)
      dsimp [x,f,g]
      rw [inc_dot,hc]
      unfold quad
      push_cast
      ring
    have hh := word_pair_bound x f g 0 2 (by norm_num) hinj hGram
    rw [edge_type_card] at hh
    exact hh
  have hB : B.card≤n^13*(4*(n*n)+1)^2 := by
    have hh := finite_fiber_bound anchor ((4*(n*n)+1)^2) hFib
    rw [Fintype.card_coe] at hh
    exact hh.trans (Nat.mul_le_mul_right _ (diamond_embedding_count n))
  have hB' : B.card≤25*(n+1)^17 := hB.trans (word_scale_bound n 13)
  have hN : (n+1)^6≤(n+1)^17 :=
    Nat.pow_le_pow_right (show 0<n+1 by omega) (by decide)
  have hn6 : n^6≤(n+1)^17 := (Nat.pow_le_pow_left (show n≤n+1 by omega) 6).trans hN
  have hpart : B.card+S.card=R.card := Finset.card_filter_add_card_filter_not (s:=R) HasDiamond
  have hs := graph_split_card (D:=4) F
  change R.card+(highRows F 4).card=F.card at hs
  omega

/-- Simonovits–Sós 1980, concrete square-grid question in Problem 7.2:
the affirmative polynomial family assertion. No restriction on varying k. -/
theorem polynomial_square_grid_intersections :
    ∃ C : ℕ,∀ n (F : Finset (Graph n)),FamilyOK GridTarget F→F.card≤C*(n+1)^17 :=
  ⟨27,fun _ F hF=>square_grid_explicit_bound F hF⟩

end SSGraphIntersections

#print axioms SSGraphIntersections.polynomial_square_grid_intersections
