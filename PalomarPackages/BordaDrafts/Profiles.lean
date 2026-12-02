module

public import Borda

@[expose] public section
namespace Borda.Draft
open Finset
variable {n m : Nat} (D : Borda.Draft n m)

/-- A positive-Borda profile gives each agent every integer score 1,...,m
exactly once on the goods. Labelling each good by its actual pick time,
the second condition states exactly that every pick maximizes that agent's
score over the remaining goods. -/
def Sincere (v : Fin n → Nat → Nat) : Prop :=
  (∀ i, Set.BijOn (v i) (range m : Finset Nat) (Icc 1 m : Finset Nat)) ∧
  ∀ i p, p ∈ D.bundle i → ∀ t < m, p < t → v i t < v i p

/-- Fair under every simultaneous profile of genuine positive Borda
bijections which induces the draft (goods named by their pick times). -/
def ProfilesUniversal : Prop :=
  ∀ v, D.Sincere v → ∀ i j : Fin n, i ≠ j → ∀ x ∈ D.bundle j,
    ∑ t ∈ (D.bundle j).erase x, v i t ≤ ∑ t ∈ D.bundle i, v i t

theorem score_strict {key : Nat → Nat} {p q : Nat} (hp : p < m) (h : key p < key q) :
    score m key q < score m key p := by
  apply card_lt_card
  have hs : ((range m).filter fun t => key q ≤ key t) ⊆ ((range m).filter fun t => key p ≤ key t) :=
    fun t ht => by
      obtain ⟨htm,ht'⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨htm,le_trans h.le ht'⟩
  apply (ssubset_iff_of_subset hs).mpr
  exact ⟨p,mem_filter.mpr ⟨mem_range.mpr hp,le_rfl⟩,fun ht => h.not_ge (mem_filter.mp ht).2⟩

theorem score_bij {key : Nat → Nat} (h : Set.InjOn key (range m : Finset Nat)) :
    Set.BijOn (score m key) (range m : Finset Nat) (Icc 1 m : Finset Nat) := by
  have Hmap : Set.MapsTo (score m key) (range m : Finset Nat) (Icc 1 m : Finset Nat) :=
    fun p hp => mem_Icc.mpr ⟨score_pos (mem_range.mp hp) key,score_le key p⟩
  have Hinj : Set.InjOn (score m key) (range m : Finset Nat) := by
    intro p hp q hq he
    rcases lt_trichotomy (key p) (key q) with hl | heq | hl
    · exact False.elim ((score_strict (mem_range.mp hp) hl).ne he.symm)
    · exact h hp hq heq
    · exact False.elim ((score_strict (mem_range.mp hq) hl).ne he)
  have Hs : (range m).image (score m key) ⊆ Icc 1 m := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact Hmap hp
  have He : (range m).image (score m key) = Icc 1 m := eq_of_subset_of_card_le Hs (by
    rw [card_image_of_injOn Hinj,card_range,Nat.card_Icc]; omega)
  refine ⟨Hmap,Hinj,?_⟩
  intro b hb
  obtain ⟨a,ha,hab⟩ := mem_image.mp (He ▸ hb : b ∈ (range m).image (score m key))
  exact ⟨a,ha,hab⟩

private theorem score_of_values {v : Nat → Nat}
    (h : Set.BijOn v (range m : Finset Nat) (Icc 1 m : Finset Nat)) {p : Nat} (hp : p < m) :
    score m (fun u => m-v u) p = v p := by
  have hpv := mem_Icc.mp (h.mapsTo (mem_range.mpr hp))
  have he : score m (fun u => m-v u) p = (Icc 1 (v p)).card := by
    apply card_bij (fun t _ => v t)
    · intro t ht
      obtain ⟨ht,hle⟩ := mem_filter.mp ht
      change m - v p ≤ m - v t at hle
      have htv := mem_Icc.mp (h.mapsTo ht)
      exact mem_Icc.mpr ⟨htv.1,by omega⟩
    · intro t ht u hu e
      exact h.injOn (mem_filter.mp ht).1 (mem_filter.mp hu).1 e
    · intro b hb
      obtain ⟨hb1,hb2⟩ := mem_Icc.mp hb
      have hb' : b ∈ Icc 1 m := mem_Icc.mpr ⟨hb1,hb2.trans hpv.2⟩
      obtain ⟨t,ht,he⟩ := h.surjOn hb'
      exact ⟨t,mem_filter.mpr ⟨ht,by change m - v p ≤ m - v t; omega⟩,he⟩
  rw [he,Nat.card_Icc]; omega

/-- Equivalence, not an assumption: testing one observer's admissible
orders is equivalent to fairness for *all* realized positive-Borda profiles.
For the reverse implication the other players all rank chronologically. -/
theorem profiles_iff : D.ProfilesUniversal ↔ D.Universal := by
  constructor
  · intro H i j hij key hk x hx
    let k (a : Fin n) : Nat → Nat := if a = i then key else id
    have hk' (a : Fin n) : D.Admissible a (k a) := by
      by_cases h : a = i
      · subst a; simpa [k] using hk
      · simpa only [k,h,ite_false] using D.admissible_id a
    let v (a : Fin n) := score m (k a)
    have hv : D.Sincere v := ⟨fun a => score_bij (hk' a).1,
      fun a p hp t htm hpt => score_strict (D.turn_lt hp) ((hk' a).2 p hp t htm hpt)⟩
    simpa [v,k] using H v hv i j hij x hx
  · intro H v hv i j hij x hx
    let key (t : Nat) := m-v i t
    have hvalid {t : Nat} (ht : t < m) := (mem_Icc.mp ((hv.1 i).mapsTo (mem_range.mpr ht))).2
    have hk : D.Admissible i key := by
      constructor
      · intro p hp q hq e
        apply (hv.1 i).injOn hp hq
        have h1 := hvalid (mem_range.mp hp)
        have h2 := hvalid (mem_range.mp hq)
        dsimp [key] at e; omega
      · intro p hp t ht hpt
        have h1 := hvalid (D.turn_lt hp)
        have h2 := hvalid ht
        have h3 := hv.2 i p hp t ht hpt
        dsimp [key]; omega
    have H' := H i j hij key hk x hx
    have h1 : (∑ t ∈ (D.bundle j).erase x, score m key t) =
        ∑ t ∈ (D.bundle j).erase x, v i t :=
      sum_congr rfl fun t ht => score_of_values (hv.1 i) (D.turn_lt (mem_erase.mp ht).2)
    have h2 : (∑ t ∈ D.bundle i, score m key t) = ∑ t ∈ D.bundle i, v i t :=
      sum_congr rfl fun t ht => score_of_values (hv.1 i) (D.turn_lt ht)
    rwa [h1,h2] at H'

end Borda.Draft
