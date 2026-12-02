module

public import HegartyUniform

@[expose] public section

namespace HegartySharper
open HegartyOneSided

theorem window_bound_local (D : ℤ)
    (A : Finset ℤ) (s t : ℤ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hmax : ∀ a ∈ A, a ≤ s) (_hsA : s ∈ A) (_hcut : t+s < 4*s)
    (hmin : ∀ a ∈ A, 0 ≤ a)
    (hmix : 4*((tail A s t).card:ℤ)+(A.card:ℤ)≤(dilate (tail A s t) A).card+D) :
    deficit A ≤ deficit (lowPart A t) + 4*( (window A s t).card : ℤ) - (A.card : ℤ) + D := by
  let L := lowPart A t
  let H := tail A s t
  have hdist : Disjoint (positive L) (dilate H A) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    have hzl := (Finset.mem_filter.mp hz).1
    rcases (mem_dilate L L z).mp hzl with ⟨x,hx,y,hy,hxy⟩
    rcases (mem_dilate H A z).mp hz' with ⟨u,hu,v,hv,huv⟩
    simp [L,lowPart] at hx hy
    simp [H,tail] at hu
    have hy0 := hmin y hy.1
    have hv0 := hmax v hv
    omega
  have hunion : positive L ∪ dilate H A ⊆ positive A := by
    intro z hz
    rw [Finset.mem_union] at hz
    apply Finset.mem_filter.mpr
    rcases hz with hz | hz
    · rcases Finset.mem_filter.mp hz with ⟨hz, hp⟩
      rcases (mem_dilate L L z).mp hz with ⟨x,hx,y,hy,hxy⟩
      refine ⟨(mem_dilate A A z).mpr ⟨x, ?_, y, ?_, hxy⟩, hp⟩
      · exact (Finset.mem_filter.mp hx).1
      · exact (Finset.mem_filter.mp hy).1
    · rcases (mem_dilate H A z).mp hz with ⟨u,hu,v,hv,huv⟩
      simp [H, tail] at hu
      refine ⟨(mem_dilate A A z).mpr ⟨u,hu.1,v,hv,huv⟩, ?_⟩
      have hv0 := hmax v hv
      omega
  have hp := Finset.card_le_card hunion
  rw [Finset.card_union_of_disjoint hdist] at hp
  change 4*(H.card:ℤ)+(A.card:ℤ)≤(dilate H A).card+D at hmix
  have hsum := count_partition A s t hs
  change L.card + (window A s t).card + H.card = A.card at hsum
  change 4*(A.card : ℤ) - (positive A).card ≤
    4*(L.card : ℤ) - (positive L).card + 4*((window A s t).card : ℤ) - (A.card : ℤ) + D
  omega


theorem window_bound_last (A : Finset ℤ) (s : ℤ) (hs : 0<s)
    (hmax : ∀ a∈A,a≤s) (hsA : s∈A) (hmin : ∀ a∈A,0≤a) :
    deficit A ≤ deficit (lowPart A (3*s-1)) + 4*((window A s (3*s-1)).card:ℤ) - (A.card:ℤ)+4 := by
  have htail : tail A s (3*s-1)={s} := by
    ext a
    simp only [tail,Finset.mem_filter,Finset.mem_singleton]
    constructor
    · intro ha
      have hh := hmax a ha.1
      omega
    · intro ha
      subst a
      exact ⟨hsA,by omega⟩
  have hD : dilate ({s}:Finset ℤ) A=A.image (fun a=>4*s-a) := by
    ext z
    rw [mem_dilate,Finset.mem_image]
    constructor
    · rintro ⟨a,ha,b,hb,he⟩
      simp only [Finset.mem_singleton] at ha
      exact ⟨b,hb,by omega⟩
    · rintro ⟨b,hb,he⟩
      exact ⟨s,by simp,b,hb,he⟩
  have hcard : (dilate ({s}:Finset ℤ) A).card=A.card := by
    rw [hD]
    apply Finset.card_image_of_injective
    intro a b h
    change 4*s-a=4*s-b at h
    omega
  apply window_bound_local 4 A s (3*s-1) (by omega) (by omega) hmax hsA (by omega) hmin
  rw [htail,hcard]
  simp; omega


theorem one_sided_sharp_from_mixed (D : ℤ) (hD : MixedBound D) (hDpos : 4 ≤ D) :
  ∀ A : Finset ℤ, 0 ∈ A → (∀ a ∈ A, 0 ≤ a) →
    deficit A ≤ 3*D+1 := by
  have main : ∀ n : ℕ, ∀ A : Finset ℤ, A.card = n → 0 ∈ A →
    (∀ a ∈ A, 0 ≤ a) → deficit A ≤ 3*D+1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro A hcard hzero hmin
      let s := A.max' ⟨0,hzero⟩
      have hsA : s ∈ A := Finset.max'_mem _ _
      have hs : 0 ≤ s := hmin s hsA
      have hmax : ∀ a ∈ A, a ≤ s := fun a ha => Finset.le_max' _ _ ha
      by_cases hpos : 0 < s
      · by_contra hh
        have hfirst : lowPart A 0 = {0} := by
          ext a
          simp [lowPart]
          constructor
          · intro h
            have := hmin a h.1
            omega
          · intro h
            subst a
            simp [hzero]
        have hdef0 : deficit {0} = 4 := by decide
        have h0 := window_bound D hD A s 0 hs (by omega) hmax hsA (by omega) hmin
        rw [hfirst,hdef0] at h0
        have hother (t : ℤ) (ht : 0 ≤ t) (ht' : t + s < 4*s) :
            (A.card : ℤ) - D < 4*((window A s t).card : ℤ) := by
          have hsub : lowPart A t ⊆ A := Finset.filter_subset _ _
          have hnot : s ∉ lowPart A t := by
            simp [lowPart,hsA]
            omega
          have hlt : (lowPart A t).card < A.card := by
            have hss : lowPart A t ⊂ A := Finset.ssubset_iff_subset_ne.mpr
              ⟨hsub, fun heq => hnot (heq.symm ▸ hsA)⟩
            exact Finset.card_lt_card hss
          have hlt' : (lowPart A t).card < n := hcard ▸ hlt
          have hzero' : 0 ∈ lowPart A t := by simp [lowPart,hzero,ht]
          have hmin' : ∀ a ∈ lowPart A t, 0 ≤ a := fun a ha => hmin a (hsub ha)
          have hpre := ih _ hlt' (lowPart A t) rfl hzero' hmin'
          have hw := window_bound D hD A s t hs ht hmax hsA ht' hmin
          omega
        have h1 := hother s hs (by omega)
        have h2 := hother (2*s) (by omega) (by omega)
        have h3 := window_bound_last A s hpos hmax hsA hmin
        have hlast_sub : lowPart A (3*s-1) ⊆ A := Finset.filter_subset _ _
        have hlast_not : s ∉ lowPart A (3*s-1) := by simp [lowPart,hsA]; omega
        have hlast_lt : (lowPart A (3*s-1)).card < A.card := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hlast_sub,fun heq=>hlast_not (heq.symm ▸ hsA)⟩)
        have hlast_pre := ih _ (hcard ▸ hlast_lt) (lowPart A (3*s-1)) rfl
          (by simp [lowPart,hzero]; omega) (fun a ha=>hmin a (hlast_sub ha))
        have hall := sum_four_windows A s hpos hzero hsA
        omega
      · have hs0 : s = 0 := by omega
        have hAs : A = {0} := by
          ext a
          simp
          constructor
          · intro ha
            have := hmin a ha
            have := hmax a ha
            omega
          · intro ha
            subst a
            exact hzero
        rw [hAs]
        have hdef0 : deficit {0} = 4 := by decide
        rw [hdef0]
        omega
  intro A h0 hn
  exact main A.card A rfl h0 hn


theorem uniform_one_sided_sharper (A : Finset ℤ) (hzero : 0∈A) (hmin : ∀ a∈A,0≤a) :
    4*(A.card:ℤ)≤((((A.product A).image (fun z=>4*z.1-z.2)).filter (fun z=>0<z)).card:ℤ)+18433 := by
  have hM : MixedBound 6144 := HegartyMixed.mixed_bound
  have h := one_sided_sharp_from_mixed 6144 hM (by decide) A hzero hmin
  unfold deficit positive dilate at h
  omega

#print axioms uniform_one_sided_sharper
end HegartySharper
