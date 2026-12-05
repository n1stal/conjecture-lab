module
public import SSGraphAssemble
public import SSGraphPathGeometry

@[expose] public section
namespace SSGraphIntersections
open Finset
open scoped Classical

/-- Exact finite polynomial envelope for the whole arbitrary-varying-k
disjoint-equal-path intersection problem. -/
theorem path_union_explicit_bound {n : ℕ} (F : Finset (Graph n))
    (hF : FamilyOK PathTarget F) : F.card≤26*(n+1)^6 := by
  classical
  by_cases hb : F.card≤1
  · have hp : 1≤(n+1)^6 := Nat.one_le_pow _ _ (by omega)
    omega
  have hlarge : 1<F.card := by omega
  let R := F\highRows F 2
  have hhigh : (highRows F 2).card≤n^4 := by
    apply highRows_bound
    intro G hG H hH hne v
    obtain ⟨k,hk,e,hEmb⟩:=hF.2 G hG H hH hne
    exact path_deg_bound hEmb v
  have hnonempty : ∀ G∈F,G.Nonempty := by
    intro G hG
    obtain ⟨H,hH,hne⟩:=Finset.exists_mem_ne hlarge G
    obtain ⟨k,hk,e,hEmb⟩:=hF.2 G hG H hH hne.symm
    have hc:=path_edge_card (valid_inter (hF.1 G hG)) hEmb hk
    have hpos : 0<(G∩H).card := by rw [hc]; exact Nat.mul_pos (by omega) (by omega)
    exact (card_pos.mp hpos).mono inter_subset_left
  have hkeys : ∀ G∈R,∃ e : Edge n,e∈G := by
    intro G hG
    exact hnonempty G (mem_sdiff.mp hG).1
  choose key hkey using hkeys
  let anchor : R→Edge n := fun G=>key G.1 G.2
  have hFib (e : Edge n) : Fintype.card {G : R // anchor G=e}≤(4*(n*n)+1)^2 := by
    let I := {G : R // anchor G=e}
    let x : I→Edge n→ℝ := fun G=>inc G.1.1
    let f : I→List (Vtx n) := fun G=>pathWord G.1.1 e.1 e.2
    let g : I→List (Vtx n) := fun G=>pathWord G.1.1 e.2 e.1
    have hinj : Function.Injective x := by
      intro G H he
      exact Subtype.ext (Subtype.ext (inc_injective he))
    have hGram : ∀ G H : I,G≠H→
        (∑ a,x G a*x H a)=1*quad 1 (lcp (f G) (f H)+lcp (g G) (g H)) := by
      intro G H hne
      have hne' : G.1.1≠H.1.1 := fun he=>hne (Subtype.ext (Subtype.ext he))
      have hGF : G.1.1∈F := (mem_sdiff.mp G.1.2).1
      have hHF : H.1.1∈F := (mem_sdiff.mp H.1.2).1
      obtain ⟨k,hk,p,hEmb⟩:=hF.2 _ hGF _ hHF hne'
      have hv := valid_inter (H:=H.1.1) (hF.1 _ hGF)
      have hea : e∈G.1.1 := by
        have hh:=hkey G.1.1 G.1.2
        change anchor G.1∈G.1.1 at hh
        rwa [G.2] at hh
      have heb : e∈H.1.1 := by
        have hh:=hkey H.1.1 H.1.2
        change anchor H.1∈H.1.1 at hh
        rwa [H.2] at hh
      have heI := graph_mem_adj hv (mem_inter.mpr ⟨hea,heb⟩)
      have hc := path_anchor_card hv hEmb hk (graph_remaining_deg G.1.2)
        (graph_remaining_deg H.1.2) heI
      dsimp [x,f,g]
      rw [inc_dot,hc]
      unfold quad
      push_cast
      ring
    have hh := word_pair_bound x f g 1 1 (by norm_num) hinj hGram
    rw [edge_type_card] at hh
    exact hh
  have hR : R.card≤(n*n)*(4*(n*n)+1)^2 := by
    have hh := finite_fiber_bound anchor ((4*(n*n)+1)^2) hFib
    rw [Fintype.card_coe,edge_type_card] at hh
    exact hh
  have hR' : R.card≤25*(n+1)^6 := hR.trans (by simpa only [pow_two] using word_scale_bound n 2)
  have hh : n^4≤(n+1)^6 := by
    exact (Nat.pow_le_pow_left (show n≤n+1 by omega) 4).trans
      (Nat.pow_le_pow_right (show 0<n+1 by omega) (by decide))
  have hs := graph_split_card (D:=2) F
  change R.card+(highRows F 2).card=F.card at hs
  omega

/-- Simonovits–Sós 1980, Problem 7.1: the polynomial family assertion,
with the genuine complete pair intersections and arbitrary pairwise k. -/
theorem polynomial_path_union_intersections :
    ∃ C : ℕ,∀ n (F : Finset (Graph n)),FamilyOK PathTarget F→F.card≤C*(n+1)^6 :=
  ⟨26,fun _ F hF=>path_union_explicit_bound F hF⟩

end SSGraphIntersections

#print axioms SSGraphIntersections.polynomial_path_union_intersections
