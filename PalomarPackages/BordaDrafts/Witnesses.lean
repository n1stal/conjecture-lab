module

public import Borda

@[expose] public section
namespace Borda.Draft
open Finset
variable {n m : Nat} (D : Borda.Draft n m)

theorem nonempty_of_universal (hu : D.Universal) (hm : n < m) (i : Fin n) :
    (D.bundle i).Nonempty := by
  rcases (D.bundle i).eq_empty_or_nonempty with h | h; swap; exact h
  exfalso
  have ha (j : Fin n) : (D.bundle j).card ≤ 1 := by
    by_contra! h'
    exact D.empty_forbids_pair hu h h'
  have H := sum_le_sum (s:=univ) (f:=fun j => (D.bundle j).card) (g:=fun _ => 1) (fun j _ => ha j)
  have hc : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint D.bundle :=
    fun i _ j _ hij => D.disjoint i j hij
  rw [← card_biUnion hc,D.cover] at H
  have H' : m ≤ n := by simpa using H
  omega

theorem top_three (S : Finset Nat) (hc : S.card ≤ 3) {p : Nat} (h : p ∈ S) (hp : p < m) :
    m-2 ≤ score m (front m S) p := by
  have B := card_filter_add_card_filter_not (s:=range m) (fun t => front m S p ≤ front m S t)
  have HS : ((range m).filter fun t => ¬ front m S p ≤ front m S t) ⊆ S.erase p := by
    intro t ht
    obtain ⟨_,hbad⟩ := mem_filter.mp ht
    apply mem_erase.mpr
    refine ⟨?_, ?_⟩
    · rintro rfl; exact hbad le_rfl
    · by_contra htS
      simp only [front,h,htS,ite_true,ite_false] at hbad
      omega
  have H := card_le_card HS
  rw [card_erase_of_mem h] at H
  rw [card_range] at B
  unfold score
  omega

theorem singleton_forbids_triple (hu : D.Universal) (hm : 5 ≤ m) {i j : Fin n}
    (hi : (D.bundle i).card = 1) : (D.bundle j).card ≤ 2 := by
  by_contra! h
  have hij : i ≠ j := by rintro rfl; omega
  obtain ⟨p,hp⟩ := card_eq_one.mp hi
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := two_lt_card.mp h
  let S : Finset Nat := {p,a,b}
  let key := front m S
  have hpS : p ∈ S := by simp [S]
  have had : D.Admissible i key := D.front_admiss _ _ (by
    intro r hr _ _ _
    rw [hp,mem_singleton] at hr; exact hr ▸ hpS)
  have H := hu i j hij key had c hc
  rw [hp, sum_singleton] at H
  have hsub : ({a,b} : Finset Nat) ⊆ (D.bundle j).erase c := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact mem_erase.mpr ⟨hac,ha⟩
    · exact mem_erase.mpr ⟨hbc,hb⟩
  have H' := sum_le_sum_of_subset_of_nonneg (f := score m key) hsub (fun _ _ _ => Nat.zero_le _)
  rw [sum_pair hab] at H'
  have hS : S.card ≤ 3 := card_le_three
  have h1 : m-2 ≤ score m key a := top_three S hS (by simp [S]) (D.turn_lt ha)
  have h2 : m-2 ≤ score m key b := top_three S hS (by simp [S]) (D.turn_lt hb)
  have h3 := score_le (m:=m) key p
  omega

theorem earlier_singleton (hu : D.Universal) {i j : Fin n} {p t : Nat}
    (hi : D.bundle i = {p}) (ht : t ∈ D.bundle j) (hlt : t < p)
    (hj : 2 ≤ (D.bundle j).card) : False := by
  have hij : i ≠ j := by rintro rfl; rw [hi] at hj; simp at hj
  have hl : ∀ a ∈ D.bundle i, t<a := by simpa [hi] using hlt
  have H := D.late_start_floor hu hij ht hj hl
  have hm := D.turn_lt ht
  simp [hi] at H
  omega

theorem earlier_pair (hu : D.Universal) {i j : Fin n} {p q t : Nat}
    (hi : D.bundle i = {p,q}) (hpq : p < q) (ht : t ∈ D.bundle j) (hlt : t < p)
    (hj : 2 ≤ (D.bundle j).card) : p+q ≤ m := by
  have hl : ∀ a ∈ D.bundle i, t<a := by
    intro a ha
    simp only [hi,mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl <;> omega
  have hij : i ≠ j := by rintro rfl; have := hl t ht; omega
  have H := D.late_start_floor hu hij ht hj hl
  rw [hi,sum_pair hpq.ne] at H
  have hq : q < m := D.turn_lt (by simp [hi] : q ∈ D.bundle i)
  omega

/-- Sufficient criterion expressed in zero-based turn coordinates. -/
theorem sufficient (h : ∀ i, D.bundle i = {0} ∨ ∃ p q, D.bundle i = {p,q} ∧ p < q ∧ p+q ≤ m) :
    D.Universal := by
  intro i j _ key hk x hx
  have hi : m ≤ ∑ t ∈ D.bundle i, score m key t := by
    rcases h i with hs | ⟨p,q,hpq,hl,hs⟩
    · have h0 := D.score_floor hk (p:=0) (by simp [hs])
      simpa only [hs,sum_singleton,Nat.sub_zero] using h0
    · have h1 := D.score_floor hk (p:=p) (by simp [hpq])
      have h2 := D.score_floor hk (p:=q) (by simp [hpq])
      rw [hpq,sum_pair hl.ne]
      omega
  refine le_trans ?_ hi
  have hj : (D.bundle j).card ≤ 2 := by
    rcases h j with h' | ⟨p,q,h',_⟩
    · simp [h']
    · rw [h']; exact card_le_two
  have he := card_erase_of_mem hx
  have H := sum_le_card_nsmul ((D.bundle j).erase x) (score m key) m (fun t _ => score_le key t)
  rw [nsmul_eq_mul] at H
  exact H.trans (by have hc : ((D.bundle j).erase x).card ≤ 1 := by omega
                    simpa using Nat.mul_le_mul_right m hc)

end Borda.Draft
