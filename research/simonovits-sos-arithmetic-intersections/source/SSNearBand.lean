module
public import SSNearHeavy
@[expose] public section

namespace SimonovitsSos
open Finset
open scoped Classical
open scoped BigOperators
namespace NearModel

/-- Summing bounds for fixed-direction key fibres. -/
lemma key_cards_from_dir (K : Finset Key) (A : ℕ)
    (hA : ∀ d∈directions K,(dirKeys K d).card≤A) :
    K.card≤(directions K).card*A := by
  calc
    K.card = ∑ d∈directions K,(dirKeys K d).card := Finset.card_eq_sum_card_image Prod.fst K
    _ ≤ ∑ d∈directions K,A := Finset.sum_le_sum hA
    _ = (directions K).card*A := by simp

lemma weighted_key_cards_from_dir (K : Finset Key) (h A : ℕ)
    (hA : ∀ d∈directions K,h*(dirKeys K d).card≤A) :
    h*K.card≤(directions K).card*A := by
  calc
    h*K.card = ∑ d∈directions K,h*(dirKeys K d).card := by
      rw [Finset.card_eq_sum_card_image Prod.fst K,Finset.mul_sum] <;> rfl
    _ ≤ ∑ d∈directions K,A := Finset.sum_le_sum hA
    _ = (directions K).card*A := by simp

def mass {G : Finset (Finset ℕ)} (M : NearModel G) (h : ℕ) (K : Finset Key) :=
  ∑ q∈K,(M.bucket h q).card

lemma mass_le {G : Finset (Finset ℕ)} (M : NearModel G) (h : ℕ) (K : Finset Key) (B : ℕ)
    (hB : ∀ q∈K,(M.bucket h q).card≤B) : M.mass h K≤K.card*B := by
  unfold mass
  calc
    ∑ q∈K,(M.bucket h q).card ≤ ∑ q∈K,B := Finset.sum_le_sum hB
    _=K.card*B := by simp

lemma mass_split {G : Finset (Finset ℕ)} (M : NearModel G) (h : ℕ) :
    G.card=M.mass h (M.heavy h)+M.mass h (M.light h) := by
  have hsum := Finset.card_eq_sum_card_image (M.key h) G
  change G.card=M.mass h (M.keys h) at hsum
  rw [hsum]
  unfold mass heavy light
  have hp:=Finset.sum_filter_add_sum_filter_not (M.keys h) (fun q=>4*h<(M.bucket h q).card)
    (fun q=>(M.bucket h q).card)
  simpa [Nat.not_lt] using hp.symm

lemma heavy_mass_bound {n h : ℕ} {G : Finset (Finset ℕ)} (M : NearModel G)
    (hG : Admissible n G) (hh : 64≤h) (hmod : 8∣h) (hband : InBand G h) :
    M.mass h (M.heavy h)≤49*n*(directions (M.heavy h)).card := by
  have hc := key_cards_from_dir (M.heavy h) 49 (fun d _=>M.heavy_dir_card_bound hG hh hmod hband)
  calc
    M.mass h (M.heavy h) ≤ (M.heavy h).card*n := M.mass_le h _ n (fun q _=>M.bucket_card_le hG hh hband q)
    _ ≤ ((directions (M.heavy h)).card*49)*n := Nat.mul_le_mul_right n hc
    _ = _ := by ring

lemma heavy_mass_large_bound {n h : ℕ} {G : Finset (Finset ℕ)} (M : NearModel G)
    (hG : Admissible n G) (hh : 64≤h) (hmod : 8∣h) (hband : InBand G h) :
    h*M.mass h (M.heavy h)≤98*n*n := by
  have hc:= M.heavy_mass_bound hG hh hmod hband
  have hd:=M.directions_weight_bound hG hh hband (K:=M.heavy h) (Finset.filter_subset _ _)
  calc
    h*M.mass h (M.heavy h) ≤ h*(49*n*(directions (M.heavy h)).card) := Nat.mul_le_mul_left h hc
    _=49*n*(h*(directions (M.heavy h)).card) := by ring
    _≤49*n*(2*n) := Nat.mul_le_mul_left _ hd
    _=98*n*n := by ring

lemma heavy_mass_small_bound {n h : ℕ} {G : Finset (Finset ℕ)} (M : NearModel G)
    (hG : Admissible n G) (hh : 64≤h) (hmod : 8∣h) (hband : InBand G h) :
    M.mass h (M.heavy h)≤588*n*h := by
  calc
    M.mass h (M.heavy h)≤49*n*(directions (M.heavy h)).card := M.heavy_mass_bound hG hh hmod hband
    _≤49*n*(12*h) := Nat.mul_le_mul_left _ (M.heavy_directions_bound hG hh hband)
    _=588*n*h := by ring

lemma light_mass_large_bound {n h : ℕ} {G : Finset (Finset ℕ)} (M : NearModel G)
    (hG : Admissible n G) (hh : 64≤h) (hmod : 8∣h) (hband : InBand G h) :
    h*M.mass h (M.light h)≤80*n*n := by
  have hd:=M.directions_weight_bound hG hh hband (K:=M.light h) (Finset.filter_subset _ _)
  have hc := weighted_key_cards_from_dir (M.light h) h (10*n) (by
    intro d hdir
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hdir
    have hs:=M.mk_key_stats hG hh hband (Finset.mem_filter.mp hq).1
    have hsub : dirKeys (M.light h) q.1⊆dirKeys (M.keys h) q.1 := by
      intro p hp
      obtain ⟨hpL,hpd⟩:=Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpL).1,hpd⟩
    have hcard:=Finset.card_le_card hsub
    exact (Nat.mul_le_mul_left h hcard).trans (M.keys_dir_weight_bound hG hh hmod hband hs.1 hs.2.2.1))
  have hm : M.mass h (M.light h)≤(M.light h).card*(4*h) :=
    M.mass_le h _ _ (fun q hq=>(Finset.mem_filter.mp hq).2)
  calc
    h*M.mass h (M.light h)≤h*((M.light h).card*(4*h)) := Nat.mul_le_mul_left h hm
    _=4*h*(h*(M.light h).card) := by ring
    _≤4*h*((directions (M.light h)).card*(10*n)) := Nat.mul_le_mul_left _ hc
    _=40*n*(h*(directions (M.light h)).card) := by ring
    _≤40*n*(2*n) := Nat.mul_le_mul_left _ hd
    _=80*n*n := by ring

lemma light_mass_small_bound {n h : ℕ} {G : Finset (Finset ℕ)} (M : NearModel G)
    (hG : Admissible n G) (hh : 64≤h) (hmod : 8∣h) (hband : InBand G h)
    (R : Finset ℕ) (hhits : ∀ S∈G,(M.P S∩R).Nonempty) (hr : R.card≤2*h) :
    M.mass h (M.light h)≤288*n*h := by
  have hd:=M.directions_weight_bound hG hh hband (K:=M.light h) (Finset.filter_subset _ _)
  have hc:=key_cards_from_dir (M.light h) (18*R.card) (by
    intro d hd
    have hsub : dirKeys (M.light h) d⊆dirKeys (M.keys h) d := by
      intro q hq
      obtain ⟨hqL,hqd⟩:=Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hqL).1,hqd⟩
    exact (Finset.card_le_card hsub).trans (M.keys_dir_hits_bound hh hmod hband R hhits (d:=d)))
  have hm : M.mass h (M.light h)≤(M.light h).card*(4*h) :=
    M.mass_le h _ _ (fun q hq=>(Finset.mem_filter.mp hq).2)
  calc
    M.mass h (M.light h)≤(M.light h).card*(4*h) := hm
    _≤((directions (M.light h)).card*(18*R.card))*(4*h) := Nat.mul_le_mul_right _ hc
    _=72*R.card*(h*(directions (M.light h)).card) := by ring
    _≤72*R.card*(2*n) := Nat.mul_le_mul_left _ hd
    _=144*n*R.card := by ring
    _≤144*n*(2*h) := Nat.mul_le_mul_left _ hr
    _=288*n*h := by ring

/-- Upper branch: h times the entire dyadic band is O(n²). -/
lemma near_band_large {n h : ℕ} {G : Finset (Finset ℕ)} (M : NearModel G)
    (hG : Admissible n G) (hh : 64≤h) (hmod : 8∣h) (hband : InBand G h) :
    h*G.card≤200*n*n := by
  rw [M.mass_split h,Nat.mul_add]
  have h1:=M.heavy_mass_large_bound hG hh hmod hband
  have h2:=M.light_mass_large_bound hG hh hmod hband
  nlinarith [h1,h2]

/-- Lower branch: a fixed reference met by all cores gives O(nh) per band. -/
lemma near_band_small {n h : ℕ} {G : Finset (Finset ℕ)} (M : NearModel G)
    (hG : Admissible n G) (hh : 64≤h) (hmod : 8∣h) (hband : InBand G h)
    (R : Finset ℕ) (hhits : ∀ S∈G,(M.P S∩R).Nonempty) (hmin : ∀ S∈G,R.card≤S.card) :
    G.card≤900*n*h := by
  by_cases hne : G.Nonempty
  · obtain ⟨S,hS⟩:=hne
    have hr : R.card≤2*h := (hmin S hS).trans (hband S hS).2.le
    rw [M.mass_split h]
    have h1:=M.heavy_mass_small_bound hG hh hmod hband
    have h2:=M.light_mass_small_bound hG hh hmod hband R hhits hr
    nlinarith [h1,h2]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

end NearModel
end SimonovitsSos
