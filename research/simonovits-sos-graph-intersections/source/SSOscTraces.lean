module
public import SSOscTracesBalls

@[expose] public section
namespace SSGraphIntersections
open Finset
open scoped Classical

/-- Outside a fixed ground subset, all nonempty petals are disjoint, with
the rows wholly on the subset charged to its powerset. -/
lemma osc_compression_bound {β:Type} [Fintype β] [DecidableEq β]
    (A:Finset (Finset β)) (V:Finset β)
    (hs:∀ G∈A,∀ H∈A,G≠H→G∩H⊆V) :
    A.card≤2^V.card+Fintype.card β := by
  classical
  let I:=A.filter (fun G=>G⊆V)
  let O:=A.filter (fun G=>¬G⊆V)
  have hI:I.card≤2^V.card := by
    rw [←Finset.card_powerset]
    apply card_le_card
    intro G hG
    exact mem_powerset.mpr (mem_filter.mp hG).2
  have hout: ∀ G∈O,∃ e:β,e∈G ∧ e∉V := by
    intro G hG
    exact Finset.not_subset.mp (mem_filter.mp hG).2
  choose pick hp hn using hout
  let f:O→β:=fun G=>pick G.val G.property
  have inj:Function.Injective f:=by
    intro G H he
    apply Subtype.ext
    by_contra hne
    have hG:=hp G.val G.property
    have hH:=hp H.val H.property
    change f G∈G.val at hG
    change f H∈H.val at hH
    have hh:f G∈V:=hs G.val (mem_filter.mp G.property).1
      H.val (mem_filter.mp H.property).1 hne (mem_inter.mpr ⟨hG,he.symm ▸ hH⟩)
    exact hn G.val G.property hh
  have hO:O.card≤Fintype.card β:=by simpa using Fintype.card_le_of_injective f inj
  have hh:=Finset.card_filter_add_card_filter_not (s:=A) (fun G=>G⊆V)
  change I.card+O.card=A.card at hh
  omega

lemma osc_trace_fiber {n K:ℕ} {F:Finset (Graph n)} (hF:FamilyOK (OscPrefix K) F)
    {A:Finset (Graph n)} (hA:A⊆F) (R H:Graph n)
    (hA':∀ G∈A, R∩G=H) (hH:OscPrefix K H) :
    A.card ≤ 2^((2*K)^2)+n*n := by
  obtain ⟨t,ht,hl⟩:=hH
  let C:Finset (Edge n):=osupp H ×ˢ osupp H
  have hin:∀ G∈A,H⊆G:=by
    intro G hG
    rw [←hA' G hG]
    exact inter_subset_right
  have hs:∀ G∈A,∀ J∈A,G≠J → G∩J⊆C:=by
    intro G hG J hJ hne
    obtain ⟨s,_,hIJ⟩:=hF.2 _ (hA hG) _ (hA hJ) hne
    have he:=level_support_rigid hl hIJ (subset_inter (hin G hG) (hin J hJ))
    intro e he'
    exact mem_product.mpr ⟨he.symm ▸ osupp_fst he',he.symm ▸ osupp_snd he'⟩
  have hc : C.card≤(2*K)^2 := by
    change (osupp H ×ˢ osupp H).card≤_
    rw [card_product,hl.vertices,pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hcount:=osc_compression_bound A C hs
  have hb : Fintype.card (Edge n)=n*n:=by simp [Edge,Vtx]
  rw [hb] at hcount
  exact hcount.trans (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hc) _)

/-- Uniform in n, but intentionally not in the fixed prefix K. -/
theorem osc_prefix_bound (K:ℕ) :
    ∃ C:ℕ,∀ n (F:Finset (Graph n)),FamilyOK (OscPrefix K) F →
      F.card≤C*(n+1)^5 := by
  classical
  let U:=2^((2*K)^2)
  let T:=oscCball K
  refine ⟨2+T*(U+1),?_⟩
  intro n F hF
  let B:=highRows F 3
  let A:=F\B
  have hBA:B⊆F:=filter_subset _ _
  have hsplit : A.card+B.card=F.card := card_sdiff_add_card_eq_card hBA
  have hBF : B.card≤n^5 := by
    apply highRows_bound
    intro G hG H hH hne v
    obtain ⟨t,_,h⟩:=hF.2 G hG H hH hne
    exact h.bounded v
  have hAn : A.card≤1+n*n*T*(U+n*n) := by
    by_cases h0:A.Nonempty
    · obtain ⟨R,hR⟩:=h0
      have hRF:R∈F:=(mem_sdiff.mp hR).1
      have hD:DegThree R:=by
        intro v
        by_contra hh
        exact (mem_sdiff.mp hR).2 (mem_filter.mpr ⟨hRF,v,by omega⟩)
      let A':=A.erase R
      let f:Graph n→Graph n:=fun G=>R∩G
      have hpre (G:Graph n) (hG:G∈A') : OscPrefix K (f G) :=by
        have ge:=mem_erase.mp hG
        exact hF.2 R hRF G (mem_sdiff.mp ge.2).1 ge.1.symm
      have hmap : (A': Set (Graph n)).MapsTo f (oscTraceSpace R K) :=
        fun G hG=>osc_in_space (hpre G hG) inter_subset_left
      have hfib (H:Graph n) (hH:H∈oscTraceSpace R K) :
          (A'.filter (fun G=>f G=H)).card≤U+n*n :=by
        let Z:=A'.filter (fun G=>f G=H)
        by_cases h0:Z.Nonempty
        · obtain ⟨G,hG⟩:=h0
          have hh:OscPrefix K H:=(mem_filter.mp hG).2 ▸ hpre G (mem_filter.mp hG).1
          apply osc_trace_fiber hF (A:=Z) (R:=R) (H:=H) _ _ hh
          · intro J hJ
            exact (mem_sdiff.mp (mem_erase.mp (mem_filter.mp hJ).1).2).1
          · exact fun J hJ=>(mem_filter.mp hJ).2
        · have he:Z=∅:=not_nonempty_iff_eq_empty.mp h0
          change Z.card≤_
          simp [he]
      have hcard:A'.card≤(oscTraceSpace R K).card*(U+n*n):=by
        rw [card_eq_sum_card_fiberwise hmap]
        exact (oscTraceSpace R K).sum_le_card_nsmul _ _ hfib
      have hc: A'.card≤n*n*T*(U+n*n) :=
        hcard.trans (Nat.mul_le_mul_right _ (osc_space_count hD))
      have hae := card_erase_add_one hR
      change A'.card+1=A.card at hae
      omega
    · have he:A=∅:=not_nonempty_iff_eq_empty.mp h0
      simp [he]
  have hn2 : n*n≤(n+1)^2:=by nlinarith
  have hn1 : 1≤(n+1)^2:=Nat.pow_pos (by omega)
  have hU : U+n*n≤(U+1)*(n+1)^2:=by
    have h:=Nat.mul_le_mul_left U hn1
    nlinarith only [h,hn2]
  have hb : n*n*T*(U+n*n)≤T*(U+1)*(n+1)^4 := by
    calc
      _ ≤ (n+1)^2*T*((U+1)*(n+1)^2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ hn2) hU
      _ = _ := by ring
  have hn4 : (n+1)^4≤(n+1)^5:=Nat.pow_le_pow_right (by omega) (by decide)
  have h5 : n^5≤(n+1)^5:=Nat.pow_le_pow_left (by omega) 5
  have h1 : 1≤(n+1)^5:=Nat.pow_pos (by omega)
  have hfinal:=hb.trans (Nat.mul_le_mul_left (T*(U+1)) hn4)
  nlinarith only [hsplit,hBF,hAn,hfinal,h5,h1]

end SSGraphIntersections
