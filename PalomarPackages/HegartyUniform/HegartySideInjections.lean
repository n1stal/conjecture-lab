module

public import HegartyStage1Counts
@[expose] public section

open HegartyStabilityComb HegartyInitialCounts HegartyStage1Counts Finset
namespace HegartySideInjections

theorem left_pos_bound (P N : Finset ℤ) (n s2 : ℤ) (hf : FourFree (signed P N))
    (h2 : s2∈P∩T n) (hmax : ∀z∈P∩T n,z≤s2) :
    lc P n≤gc N n+gap3 P n s2+2 := by
  let A := P∩L n
  let G := A.filter (fun x=>n/2<s2-4*x)
  let B := A.filter (fun x=>¬n/2<s2-4*x)
  have h2t := Finset.mem_Icc.mp (Finset.mem_inter.mp h2).2
  have h2p := (Finset.mem_inter.mp h2).1
  have hc := Finset.card_filter_add_card_filter_not (s:=A) (fun x=>n/2<s2-4*x)
  change G.card+B.card=A.card at hc
  have hG : G.image (fun x=>s2-4*x) ⊆ T n\N := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨x,hx,hxt⟩
    have hx' := Finset.mem_filter.mp hx
    have hxp := (Finset.mem_inter.mp hx'.1).1
    have hxl := Finset.mem_Icc.mp (Finset.mem_inter.mp hx'.1).2
    have ht' : t∉N := fun htn=>hf x (signed_pos hxp) s2 (signed_pos h2p) (-t) (signed_neg htn) (by omega)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,ht'⟩
  have hg := Finset.card_le_card hG
  rw [Finset.card_image_of_injective _ (by intro a b h; change s2-4*a=s2-4*b at h; omega)] at hg
  have hBb : ∀ x∈B,s2-n/2≤4*x ∧ 4*x≤(n+1)/2 := by
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    have hxl := Finset.mem_Icc.mp (Finset.mem_inter.mp hx'.1).2
    omega
  have hb := card_scaled_interval B (s2-n/2) ((n+1)/2) 4 (by decide) (by omega) hBb
  have h3 := gap3_exact P n s2 h2 hmax
  change (A.card:ℤ)≤gc N n+gap3 P n s2+2
  unfold gc
  omega

theorem left_neg_bound (P N : Finset ℤ) (n s1 : ℤ) (hf : FourFree (signed P N))
    (h1 : s1∈P∩T n) (hmin : ∀z∈P∩T n,s1≤z) :
    4*lc N n≤4*gc N n+gap1 P n s1+5 := by
  let A := N∩L n
  let G := A.filter (fun x=>s1+4*x≤n)
  let B := A.filter (fun x=>¬s1+4*x≤n)
  have h1t := Finset.mem_Icc.mp (Finset.mem_inter.mp h1).2
  have h1p := (Finset.mem_inter.mp h1).1
  have hc := Finset.card_filter_add_card_filter_not (s:=A) (fun x=>s1+4*x≤n)
  change G.card+B.card=A.card at hc
  have hG : G.image (fun x=>s1+4*x) ⊆ T n\N := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨x,hx,hxt⟩
    have hx' := Finset.mem_filter.mp hx
    have hxn := (Finset.mem_inter.mp hx'.1).1
    have hxl := Finset.mem_Icc.mp (Finset.mem_inter.mp hx'.1).2
    have ht' : t∉N := fun htn=>hf (-x) (signed_neg hxn) s1 (signed_pos h1p) (-t) (signed_neg htn) (by omega)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,ht'⟩
  have hg := Finset.card_le_card hG
  rw [Finset.card_image_of_injective _ (by intro a b h; change s1+4*a=s1+4*b at h; omega)] at hg
  have hBb : ∀ x∈B,n-s1+1≤4*x ∧ 4*x≤(n+1)/2 := by
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    have hxl := Finset.mem_Icc.mp (Finset.mem_inter.mp hx'.1).2
    omega
  have hb := card_scaled_interval B (n-s1+1) ((n+1)/2) 4 (by decide) (by omega) hBb
  have h3 := gap1_exact P n s1 h1 hmin
  change 4*(A.card:ℤ)≤4*gc N n+gap1 P n s1+5
  unfold gc
  omega

#print axioms left_pos_bound
#print axioms left_neg_bound
end HegartySideInjections
