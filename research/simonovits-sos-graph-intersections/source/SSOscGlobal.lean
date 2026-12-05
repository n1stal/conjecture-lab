module
public import SSOscMarker
public import SSGraphAssemble
@[expose] public section
namespace SSGraphIntersections
open Finset
open scoped Classical

lemma marker_fiber_avoider {n : ℕ} {levels : Set ℕ} {A : Finset (Graph n)}
    (hA:FamilyOK (OscTarget levels) A) (hD:∀ G∈A,DegThree G)
    (M T : Graph n) (hT:T∈A) (hMT:M∉markers T) :
    (A.filter fun G=>M∈markers G).card≤n := by
  classical
  let B:=A.filter fun G=>M∈markers G
  have hex (G:B) : ∃ J : Graph n,J∈markers G.val ∧ J∈markers T := by
    have hg:=Finset.mem_filter.mp G.2
    have hne : G.val ≠ T := by intro he;exact hMT (he ▸ hg.2)
    obtain ⟨t,_,lev⟩:=hA.2 G.val hg.1 T hT hne
    exact common_marker_exists lev
  let f : B → markers T :=fun G=>⟨(hex G).choose,(hex G).choose_spec.2⟩
  have hfg (G:B) : (f G).val∈markers G.val := (hex G).choose_spec.1
  have hi : Function.Injective f := by
    intro G H he
    apply Subtype.ext
    by_contra hne
    have hg:=Finset.mem_filter.mp G.2
    have hh:=Finset.mem_filter.mp H.2
    obtain ⟨t,_,lev⟩:=hA.2 _ hg.1 _ hh.1 hne
    have hjh : (f G).1∈markers H.val :=by rw [he];exact hfg H
    have hmj : M=(f G).1 :=common_marker_unique lev hg.2 hh.2 (hfg G) hjh
    exact hMT (hmj ▸ (f G).2)
  have hc :=Fintype.card_le_of_injective f hi
  simpa only [Fintype.card_coe] using hc.trans (show Fintype.card (markers T)≤n by
    rw [Fintype.card_coe];exact markers_card (hD T hT))

lemma osc_low_global {n : ℕ} {levels : Set ℕ} {A : Finset (Graph n)}
    (hA:FamilyOK (OscTarget levels) A) (hD:∀ G∈A,DegThree G) :
    A.card≤(n*n+1)^3+1 := by
  classical
  by_cases hu:∃ M:Graph n,∀ G∈A,M∈markers G
  · obtain ⟨M,hM⟩:=hu
    let t:=(osupp M).card
    let r:=3*t/2+(t-1)
    have hs (G:Graph n) (hG:G∈A) (H:Graph n) (hH:H∈A) (hne:G≠H) :
        (G∩H).card=r ∨ (G∩H).card=r+1 ∨ (G∩H).card=r+2 := by
      obtain ⟨j,_,lev⟩:=hA.2 _ hG _ hH hne
      obtain ⟨J,hj,hmark,hcard,huni⟩:=lev.marker
      have hmG:=mem_markers.mp (hM G hG)
      have hmH:=mem_markers.mp (hM H hH)
      have he:=huni M (Finset.subset_inter hmG.1 hmH.1) hmG.2
      have hh:t=j:=by change (osupp M).card=j; rwa [he]
      simpa only [r,hh] using lev.sizes
    have h:=three_sizes_bound A r (r+1) (r+2) hs
    have hh : A.card≤(n*n+1)^3:= by simpa [Edge,Vtx] using h
    omega
  · by_cases h0:A.Nonempty
    · obtain ⟨R,hR⟩:=h0
      let B:=A.erase R
      have hsub : B ⊆ (markers R).biUnion (fun M=>A.filter fun G=>M∈markers G) :=by
        intro G hG
        have hh:=mem_erase.mp hG
        obtain ⟨t,_,lev⟩:=hA.2 G hh.2 R hR hh.1
        obtain ⟨M,hMG,hMR⟩:=common_marker_exists lev
        exact mem_biUnion.mpr ⟨M,hMR,mem_filter.mpr ⟨hh.2,hMG⟩⟩
      have hfib (M:Graph n) (hM:M∈markers R) : (A.filter fun G=>M∈markers G).card≤n :=by
        have hn : ¬ ∀ G∈A,M∈markers G := fun h=>hu ⟨M,h⟩
        push Not at hn
        obtain ⟨T,hT,hh⟩:=hn
        exact marker_fiber_avoider hA hD M T hT hh
      have hs : B.card≤(markers R).card*n :=
        (card_le_card hsub).trans (card_biUnion_le.trans (by
          simpa only [nsmul_eq_mul, Nat.cast_id] using (markers R).sum_le_card_nsmul _ _ hfib))
      have hb : B.card≤n*n := hs.trans (Nat.mul_le_mul_right _ (markers_card (hD R hR)))
      have hbig : n*n ≤ (n*n+1)^3 :=by
        calc n*n ≤ n*n+1:=by omega
             _ ≤ (n*n+1)^3 := Nat.le_self_pow (by decide : 3 ≠ 0) _
      have he:=card_erase_add_one hR
      change B.card+1=A.card at he
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp h0]

/-- Uniform bound independent of the set of admissible marker sizes. -/
theorem osc_global_bound (levels : Set ℕ) {n : ℕ} (F : Finset (Graph n))
    (hF:FamilyOK (OscTarget levels) F) : F.card≤3*(n+1)^6 := by
  classical
  let A:=F \ highRows F 3
  have hsub:A⊆F:=Finset.sdiff_subset
  have hA:=family_sub hF hsub
  have hD : ∀ G∈A,DegThree G := by
    intro G hG v
    have hh:=mem_sdiff.mp hG
    by_contra! ha
    exact hh.2 (mem_filter.mpr ⟨hh.1,v,ha⟩)
  have hcross:∀ G∈F,∀ H∈F,G≠H→∀v,deg (G∩H) v≤3:=by
    intro G hG H hH he
    obtain ⟨_,_,lev⟩:=hF.2 _ hG _ hH he
    exact lev.bounded
  have hhi: (highRows F 3).card≤n^5:=highRows_bound hcross
  have hlow:=osc_low_global hA hD
  have ht:(n*n+1)^3≤(n+1)^6:=by
    calc _ ≤ ((n+1)^2)^3:=Nat.pow_le_pow_left (by nlinarith) 3
         _ = _ := by ring
  have hhi' : n^5≤(n+1)^6:=
    (Nat.pow_le_pow_left (show n≤n+1 by omega) 5).trans
      (Nat.pow_le_pow_right (show 0<n+1 by omega) (by decide))
  have hpos:1≤(n+1)^6:=Nat.pow_pos (by omega)
  have he : A.card+(highRows F 3).card=F.card :=
    card_sdiff_add_card_eq_card (Finset.filter_subset _ F)
  omega
end SSGraphIntersections
#print axioms SSGraphIntersections.osc_global_bound


