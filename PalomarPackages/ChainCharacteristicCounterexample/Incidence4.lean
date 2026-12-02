module
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.NormNum
@[expose] public section

open Set
namespace LWW

variable {E : Type*} [Finite E]

/-- A finite point-line-plane incidence geometry specifying a simple rank-four matroid. -/
structure Incidence4 (Ls Hs : Set (Set E)) : Prop where
  line_card : ∀ L ∈ Ls, 2 ≤ L.ncard
  line_exists : ∀ a b : E, a ≠ b → ∃! L, L ∈ Ls ∧ a ∈ L ∧ b ∈ L
  plane_closed : ∀ H ∈ Hs, ∀ L ∈ Ls, ∀ a b : E,
    a ≠ b → a ∈ H → b ∈ H → a ∈ L → b ∈ L → L ⊆ H
  plane_exists : ∀ I : Set E, I.ncard = 3 → (∀ L ∈ Ls, ¬ I ⊆ L) →
    ∃! H, H ∈ Hs ∧ I ⊆ H
  plane_triple : ∀ H ∈ Hs, ∃ I ⊆ H, I.ncard = 3 ∧ ∀ L ∈ Ls, ¬ I ⊆ L
  plane_proper : ∀ H ∈ Hs, H ≠ univ
  nonempty_planes : Hs.Nonempty

variable {Ls Hs : Set (Set E)}

def incidenceIndependent (Ls Hs : Set (Set E)) (I : Set E) : Prop :=
  I.ncard ≤ 4 ∧ (∀ L ∈ Ls, (I ∩ L).ncard ≤ 2) ∧
    ∀ H ∈ Hs, (I ∩ H).ncard ≤ 3

omit [Finite E] in
theorem incidence_indep_empty : incidenceIndependent Ls Hs (∅ : Set E) := by
  simp [incidenceIndependent]

theorem incidence_indep_mono {I J : Set E} (h : incidenceIndependent Ls Hs J) (hIJ : I ⊆ J) :
    incidenceIndependent Ls Hs I := by
  refine ⟨(Set.ncard_le_ncard hIJ).trans h.1,?_,?_⟩
  · intro L hL
    exact (Set.ncard_le_ncard (inter_subset_inter_left _ hIJ)).trans (h.2.1 L hL)
  · intro H hH
    exact (Set.ncard_le_ncard (inter_subset_inter_left _ hIJ)).trans (h.2.2 H hH)

theorem incidence_indep_small {I : Set E} (hI : I.ncard ≤ 2) :
    incidenceIndependent Ls Hs I := by
  refine ⟨by omega,?_,?_⟩
  · intro L _
    exact (ncard_inter_le_ncard_left I L).trans hI
  · intro H _
    have h := (ncard_inter_le_ncard_left I H).trans hI
    omega

theorem incidence_indep_triple_iff {I : Set E} (hI : I.ncard = 3) :
    incidenceIndependent Ls Hs I ↔ ∀ L ∈ Ls, ¬ I ⊆ L := by
  constructor
  · intro h L hL hIL
    have h' := h.2.1 L hL
    rw [inter_eq_left.mpr hIL,hI] at h'
    omega
  · intro h
    refine ⟨by omega,?_,?_⟩
    · intro L hL
      have hs : I ∩ L ⊂ I := ssubset_of_subset_of_ne inter_subset_left (by
        intro he
        exact h L hL (he ▸ inter_subset_right))
      have hc := ncard_lt_ncard hs
      omega
    · intro H _
      exact (ncard_inter_le_ncard_left I H).trans (by omega)

theorem pair_from_card {S : Set E} (h : 2 ≤ S.ncard) :
    ∃ a b : E, a ∈ S ∧ b ∈ S ∧ a ≠ b := by
  by_contra hn
  push Not at hn
  have hs : S.Subsingleton := fun a ha b hb => hn a b ha hb
  have hc := Set.ncard_le_one_iff_subsingleton.mpr hs
  omega

omit [Finite E] in
theorem Incidence4.line_unique_pair (D : Incidence4 Ls Hs)
    {L K : Set E} (hL : L ∈ Ls) (hK : K ∈ Ls) {a b : E}
    (hab : a ≠ b) (haL : a ∈ L) (hbL : b ∈ L) (haK : a ∈ K) (hbK : b ∈ K) :
    L = K := by
  obtain ⟨Q,_,hu⟩ := D.line_exists a b hab
  exact (hu L ⟨hL,haL,hbL⟩).trans (hu K ⟨hK,haK,hbK⟩).symm

omit [Finite E] in
theorem Incidence4.line_of_pair (D : Incidence4 Ls Hs) {I : Set E} (hI : I.ncard = 2) :
    ∃ L ∈ Ls, I ⊆ L := by
  obtain ⟨a,b,hab,rfl⟩ := ncard_eq_two.mp hI
  obtain ⟨L,hL,_⟩ := D.line_exists a b hab
  refine ⟨L,hL.1,?_⟩
  intro x hx
  simp only [mem_insert_iff,mem_singleton_iff] at hx
  rcases hx with rfl|rfl
  · exact hL.2.1
  · exact hL.2.2

theorem Incidence4.line_unique_set (D : Incidence4 Ls Hs)
    {I L K : Set E} (hI : 2 ≤ I.ncard) (hL : L ∈ Ls) (hK : K ∈ Ls)
    (hIL : I ⊆ L) (hIK : I ⊆ K) : L = K := by
  obtain ⟨a,b,ha,hb,hab⟩ := pair_from_card hI
  exact D.line_unique_pair hL hK hab (hIL ha) (hIL hb) (hIK ha) (hIK hb)

theorem Incidence4.plane_unique_set (D : Incidence4 Ls Hs)
    {I H K : Set E} (hI : I.ncard=3) (hi : incidenceIndependent Ls Hs I)
    (hH : H ∈ Hs) (hK : K ∈ Hs) (hIH : I ⊆ H) (hIK : I ⊆ K) : H = K := by
  obtain ⟨P,_,hu⟩ := D.plane_exists I hI ((incidence_indep_triple_iff hI).1 hi)
  exact (hu H ⟨hH,hIH⟩).trans (hu K ⟨hK,hIK⟩).symm

/-- Cardinality of an intersection grows by at most one when a point is inserted. -/
theorem inter_insert_ncard_le (I F : Set E) (e : E) :
    (insert e I ∩ F).ncard ≤ (I ∩ F).ncard+1 := by
  have h : insert e I ∩ F ⊆ insert e (I ∩ F) := by
    intro x hx
    rcases hx.1 with he|hi
    · exact Or.inl he
    · exact Or.inr ⟨hi,hx.2⟩
  exact (ncard_le_ncard h).trans (ncard_insert_le _ _)

theorem Incidence4.insert_pair_iff (D : Incidence4 Ls Hs)
    {I L : Set E} (hI : I.ncard=2) (hL : L ∈ Ls) (hIL : I ⊆ L) {e : E}
    (he : e ∉ I) : incidenceIndependent Ls Hs (insert e I) ↔ e ∉ L := by
  have hc : (insert e I).ncard=3 := by rw [ncard_insert_of_notMem he,hI]
  rw [incidence_indep_triple_iff hc]
  constructor
  · intro h heL
    exact h L hL (insert_subset heL hIL)
  · intro heL K hK hIK
    have heq := D.line_unique_set (I:=I) (by omega) hL hK hIL
      ((subset_insert e I).trans hIK)
    exact heL (heq ▸ hIK (mem_insert e I))

theorem Incidence4.insert_triple_iff (D : Incidence4 Ls Hs)
    {I H : Set E} (hI : I.ncard=3) (hi : incidenceIndependent Ls Hs I)
    (hH : H ∈ Hs) (hIH : I ⊆ H) {e : E} (he : e ∉ I) :
    incidenceIndependent Ls Hs (insert e I) ↔ e ∉ H := by
  have hc : (insert e I).ncard=4 := by rw [ncard_insert_of_notMem he,hI]
  constructor
  · intro hh heH
    have h' := hh.2.2 H hH
    rw [inter_eq_left.mpr (insert_subset heH hIH),hc] at h'
    omega
  · intro heH
    refine ⟨by omega,?_,?_⟩
    · intro L hL
      by_contra! hb
      have hb' := inter_insert_ncard_le I L e
      have hb'' : 2 ≤ (I ∩ L).ncard := by omega
      obtain ⟨a,b,ha,hb2,hab⟩ := pair_from_card hb''
      have hLH := D.plane_closed H hH L hL a b hab (hIH ha.1) (hIH hb2.1) ha.2 hb2.2
      have heL : e ∉ L := fun h => heH (hLH h)
      have heq : insert e I ∩ L = I ∩ L := by
        ext x
        simp only [mem_inter_iff,mem_insert_iff]
        constructor
        · rintro ⟨h1,h2⟩
          rcases h1 with rfl|h1
          · exact False.elim (heL h2)
          · exact ⟨h1,h2⟩
        · intro hx; exact ⟨Or.inr hx.1,hx.2⟩
      rw [heq] at hb
      exact (not_lt_of_ge (hi.2.1 L hL)) hb
    · intro K hK
      by_contra! hb
      have heq : insert e I ∩ K = insert e I :=
        eq_of_subset_of_ncard_le inter_subset_left (by omega)
      have hIK : insert e I ⊆ K := by
        rw [← heq]
        exact inter_subset_right
      have hHK := D.plane_unique_set hI hi hH hK hIH ((subset_insert e I).trans hIK)
      exact heH (hHK ▸ hIK (mem_insert e I))

theorem Incidence4.augment (D : Incidence4 Ls Hs) {I J : Set E}
    (hI : incidenceIndependent Ls Hs I) (hJ : incidenceIndependent Ls Hs J)
    (hc : I.ncard<J.ncard) : ∃ e ∈ J, e ∉ I ∧ incidenceIndependent Ls Hs (insert e I) := by
  by_cases hsmall : I.ncard ≤ 1
  · obtain ⟨e,heJ,heI⟩ := exists_mem_notMem_of_ncard_lt_ncard hc
    refine ⟨e,heJ,heI,incidence_indep_small ?_⟩
    rw [ncard_insert_of_notMem heI]
    omega
  · by_cases htwo : I.ncard=2
    · obtain ⟨L,hL,hIL⟩ := D.line_of_pair htwo
      have hn : ¬ J ⊆ L := by
        intro hJL
        have hj := hJ.2.1 L hL
        rw [inter_eq_left.mpr hJL] at hj
        omega
      obtain ⟨e,heJ,heL⟩ := not_subset.mp hn
      have heI : e ∉ I := fun he => heL (hIL he)
      exact ⟨e,heJ,heI,(D.insert_pair_iff htwo hL hIL heI).2 heL⟩
    · have hthree : I.ncard=3 := by have := hJ.1; omega
      obtain ⟨H,hH,_⟩ := D.plane_exists I hthree ((incidence_indep_triple_iff hthree).1 hI)
      have hn : ¬ J ⊆ H := by
        intro hJH
        have hj := hJ.2.2 H hH.1
        rw [inter_eq_left.mpr hJH] at hj
        omega
      obtain ⟨e,heJ,heH⟩ := not_subset.mp hn
      have heI : e ∉ I := fun he => heH (hH.2 he)
      exact ⟨e,heJ,heI,(D.insert_triple_iff hthree hI hH.1 hH.2 heI).2 heH⟩

noncomputable def incidenceMatroid (D : Incidence4 Ls Hs) : Matroid E :=
  (IndepMatroid.ofFinite finite_univ (incidenceIndependent Ls Hs)
    incidence_indep_empty (fun {_ _} h hs => incidence_indep_mono h hs)
    (fun {_ _} h hi hc => D.augment h hi hc) (fun {_} _ => subset_univ _)).matroid

@[simp] theorem incidenceMatroid_ground (D : Incidence4 Ls Hs) : (incidenceMatroid D).E = univ := rfl

@[simp] theorem incidenceMatroid_indep (D : Incidence4 Ls Hs) (I : Set E) :
    (incidenceMatroid D).Indep I ↔ incidenceIndependent Ls Hs I := Iff.rfl

#print axioms incidenceMatroid
end LWW
