module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace HegartyOneSided

def dilate (X Y : Finset ℤ) : Finset ℤ :=
  (X.product Y).image (fun z => 4 * z.1 - z.2)

def positive (A : Finset ℤ) : Finset ℤ :=
  (dilate A A).filter (fun z => 0 < z)

def deficit (A : Finset ℤ) : ℤ := 4 * (A.card : ℤ) - (positive A).card

def MixedBound (D : ℤ) : Prop :=
  ∀ X Y : Finset ℤ, X.Nonempty → X ⊆ Y →
    4 * (X.card : ℤ) + (Y.card : ℤ) ≤ ((dilate X Y).card : ℤ) + D

def lowPart (A : Finset ℤ) (t : ℤ) : Finset ℤ :=
  A.filter (fun a => 4 * a ≤ t)

def window (A : Finset ℤ) (s t : ℤ) : Finset ℤ :=
  A.filter (fun a => t < 4 * a ∧ 4 * a ≤ t + s)

def tail (A : Finset ℤ) (s t : ℤ) : Finset ℤ :=
  A.filter (fun a => t + s < 4 * a)

theorem mem_dilate (X Y : Finset ℤ) (z : ℤ) :
    z ∈ dilate X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, 4*x-y = z := by
  unfold dilate
  constructor
  · intro hz
    rcases Finset.mem_image.mp hz with ⟨p,hp,hpz⟩
    have h := Finset.mem_product.mp hp
    exact ⟨p.1,h.1,p.2,h.2,hpz⟩
  · rintro ⟨x,hx,y,hy,hxy⟩
    exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,hxy⟩

theorem count_partition (A : Finset ℤ) (s t : ℤ) (hs : 0 ≤ s) :
    (lowPart A t).card + (window A s t).card + (tail A s t).card = A.card := by
  have hab : Disjoint (lowPart A t) (window A s t) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp [lowPart, window] at ha hb
    omega
  have habc : Disjoint (lowPart A t ∪ window A s t) (tail A s t) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp [lowPart, window, tail] at ha hb
    rcases ha with h | h <;> omega
  have hu : lowPart A t ∪ window A s t ∪ tail A s t = A := by
    ext a
    by_cases ha : a ∈ A <;> simp [lowPart, window, tail, ha]; omega
  rw [← Finset.card_union_of_disjoint hab, ← Finset.card_union_of_disjoint habc, hu]

theorem window_bound (D : ℤ) (hD : MixedBound D)
    (A : Finset ℤ) (s t : ℤ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hmax : ∀ a ∈ A, a ≤ s) (hsA : s ∈ A) (hcut : t+s < 4*s)
    (hmin : ∀ a ∈ A, 0 ≤ a) :
    deficit A ≤ deficit (lowPart A t) + 4*( (window A s t).card : ℤ) - (A.card : ℤ) + D := by
  let L := lowPart A t
  let H := tail A s t
  have hHne : H.Nonempty := ⟨s, by simp [H, tail, hsA, hcut]⟩
  have hHsub : H ⊆ A := Finset.filter_subset _ _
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
  have hmix := hD H A hHne hHsub
  have hsum := count_partition A s t hs
  change L.card + (window A s t).card + H.card = A.card at hsum
  change 4*(A.card : ℤ) - (positive A).card ≤
    4*(L.card : ℤ) - (positive L).card + 4*((window A s t).card : ℤ) - (A.card : ℤ) + D
  omega

theorem sum_four_windows (A : Finset ℤ) (s : ℤ) (hs : 0 < s)
    (hzero : 0 ∈ A) (hsA : s ∈ A) :
    (window A s 0).card + (window A s s).card + (window A s (2*s)).card +
      (window A s (3*s-1)).card + 1 ≤ A.card := by
  let W0 := window A s 0
  let W1 := window A s s
  let W2 := window A s (2*s)
  let W3 := window A s (3*s-1)
  let U := W0 ∪ W1 ∪ W2
  have d01 : Disjoint W0 W1 := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp [W0,W1,window] at ha hb
    omega
  have d012 : Disjoint (W0 ∪ W1) W2 := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp [W0,W1,W2,window] at ha hb
    rcases ha with h | h <;> omega
  have hU : U.card = W0.card + W1.card + W2.card := by
    dsimp [U]
    rw [Finset.card_union_of_disjoint d012, Finset.card_union_of_disjoint d01]
  have hinter : (U ∩ W3).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    simp [U,W0,W1,W2,W3,window] at ha hb
    rcases ha.1 with ha' | ha' <;> rcases hb.1 with hb' | hb' <;> omega
  have hsub : U ∪ W3 ⊆ (A.erase 0).erase s := by
    intro a ha
    simp only [U,W0,W1,W2,W3,window,Finset.mem_union,Finset.mem_filter] at ha
    rw [Finset.mem_erase, Finset.mem_erase]
    rcases ha with ((ha | ha) | ha) | ha <;> exact ⟨by omega, by omega, ha.1⟩
  have hc := Finset.card_le_card hsub
  have hse : s ∈ A.erase 0 := by simp [hsA, hs.ne']
  rw [Finset.card_erase_of_mem hse, Finset.card_erase_of_mem hzero] at hc
  have he1 := Finset.card_erase_add_one hzero
  have he2 := Finset.card_erase_add_one hse
  have hu := Finset.card_union_add_card_inter U W3
  change W0.card+W1.card+W2.card+W3.card+1 ≤ A.card
  omega

theorem one_sided_from_mixed (D : ℤ) (hD : MixedBound D) (hDpos : 1 ≤ D) :
  ∀ A : Finset ℤ, 0 ∈ A → (∀ a ∈ A, 0 ≤ a) →
    deficit A ≤ 4*D := by
  have main : ∀ n : ℕ, ∀ A : Finset ℤ, A.card = n → 0 ∈ A →
    (∀ a ∈ A, 0 ≤ a) → deficit A ≤ 4*D := by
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
        have h3 := hother (3*s-1) (by omega) (by omega)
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

-- Thresholded version, for use in stability estimates.
theorem threshold_from_mixed (D : ℤ) (hD : MixedBound D) (hDpos : 1 ≤ D)
    (A : Finset ℤ) (hzero : 0 ∈ A) (hmin : ∀ a ∈ A, 0 ≤ a) (K : ℤ) :
    4 * (A.card : ℤ) ≤ (((dilate A A).filter (fun z => K < z)).card : ℤ) +
      4*D + max K 0 := by
  have hp := one_sided_from_mixed D hD hDpos A hzero hmin
  unfold deficit at hp
  by_cases hK : 0 ≤ K
  · rw [max_eq_left hK]
    let H := (dilate A A).filter (fun z => K < z)
    let L := (positive A).filter (fun z => ¬ K < z)
    have hH : (positive A).filter (fun z => K < z) = H := by
      ext z
      simp only [positive,H,Finset.mem_filter]
      constructor
      · intro h
        exact ⟨h.1.1,h.2⟩
      · intro h
        exact ⟨⟨h.1,by omega⟩,h.2⟩
    have hsplit := Finset.card_filter_add_card_filter_not (s := positive A) (fun z => K < z)
    rw [hH] at hsplit
    change H.card + L.card = (positive A).card at hsplit
    have hL : L ⊆ Finset.Icc (1 : ℤ) K := by
      intro z hz
      simp only [L,positive,Finset.mem_filter,Finset.mem_Icc] at hz ⊢
      omega
    have hc := Finset.card_le_card hL
    have hI := Int.card_Icc_of_le (a := 1) (b := K) (by omega)
    change 4 * (A.card : ℤ) ≤ (H.card : ℤ) + 4*D + K
    omega
  · rw [max_eq_right (by omega : K ≤ 0)]
    have hsub : positive A ⊆ (dilate A A).filter (fun z => K < z) := by
      intro z hz
      simp only [positive,Finset.mem_filter] at hz ⊢
      exact ⟨hz.1,by omega⟩
    have hcard := Finset.card_le_card hsub
    omega

theorem threshold_shift_from_mixed (D : ℤ) (hD : MixedBound D) (hDpos : 1 ≤ D)
    (Z : Finset ℤ) (u : ℤ) (hu : u ∈ Z) (humin : ∀ z ∈ Z, u ≤ z) (K : ℤ) :
    4 * (Z.card : ℤ) ≤ (((dilate Z Z).filter (fun z => K < z)).card : ℤ) +
      4*D + max (K-3*u) 0 := by
  let A := Z.image (fun z => z-u)
  have hzero : (0 : ℤ) ∈ A := Finset.mem_image.mpr ⟨u,hu,by omega⟩
  have hmin : ∀ a ∈ A, 0 ≤ a := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨z,hz,hza⟩
    have := humin z hz
    omega
  have hcard : A.card = Z.card :=
    Finset.card_image_of_injOn (fun a _ b _ h => by omega)
  let H := (dilate A A).filter (fun z => K-3*u < z)
  have heq : H.image (fun z => z+3*u) = (dilate Z Z).filter (fun z => K < z) := by
    ext z
    constructor
    · intro hz
      rcases Finset.mem_image.mp hz with ⟨w,hw,hwz⟩
      have hw' := Finset.mem_filter.mp hw
      rcases (mem_dilate A A w).mp hw'.1 with ⟨x,hx,y,hy,hxy⟩
      rcases Finset.mem_image.mp hx with ⟨a,ha,hax⟩
      rcases Finset.mem_image.mp hy with ⟨b,hb,hby⟩
      exact Finset.mem_filter.mpr ⟨(mem_dilate Z Z z).mpr ⟨a,ha,b,hb,by omega⟩,by omega⟩
    · intro hz
      rcases Finset.mem_filter.mp hz with ⟨hz,hzK⟩
      rcases (mem_dilate Z Z z).mp hz with ⟨x,hx,y,hy,hxy⟩
      refine Finset.mem_image.mpr ⟨z-3*u, ?_, by omega⟩
      apply Finset.mem_filter.mpr
      refine ⟨(mem_dilate A A (z-3*u)).mpr ⟨x-u,Finset.mem_image_of_mem _ hx,
        y-u,Finset.mem_image_of_mem _ hy, by omega⟩, by omega⟩
  have hcount : H.card = ((dilate Z Z).filter (fun z => K < z)).card := by
    rw [←heq]
    symm
    exact Finset.card_image_of_injOn (fun a _ b _ h => by omega)
  have h := threshold_from_mixed D hD hDpos A hzero hmin (K-3*u)
  change 4*(A.card:ℤ) ≤ (H.card:ℤ) + 4*D + max (K-3*u) 0 at h
  rw [hcard,hcount] at h
  exact h

#print axioms one_sided_from_mixed
#print axioms threshold_shift_from_mixed
end HegartyOneSided
