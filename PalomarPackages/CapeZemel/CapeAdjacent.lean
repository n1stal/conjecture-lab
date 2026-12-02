module
public import CapeMatching

@[expose] public section
namespace CapeZemel
noncomputable section
variable {α : Type*} [DecidableEq α] [LinearOrder α]
namespace BracketMatching
variable {S : Finset α}

theorem adjacent_right_only_local (M : BracketMatching S) {i j : α}
    (hiS : i ∈ S) (hij : i < j) (hgap : ∀ z ∈ S, ¬ (i < z ∧ z < j))
    (hj : j ∈ M.rights) (hi : i ∉ M.rights) : (i,j) ∈ M.arcs := by
  obtain ⟨p,hp,hpj⟩ := Finset.mem_image.mp hj
  have hpj' : p.2 = j := hpj
  have hpord := M.ordered p hp
  rw [hpj'] at hpord
  by_cases hpi : p.1 = i
  · have h : p = (i,j) := Prod.ext hpi hpj'
    rwa [← h]
  have hpi' : p.1 < i := by
    rcases lt_or_gt_of_ne hpi with h | h
    · exact h
    · exact False.elim (hgap p.1 (M.endpoints p hp).1 ⟨h,hpord⟩)
  obtain ⟨q,hq,hqi⟩ := M.interior p hp i hiS hpi' (by rwa [hpj'])
  have hq1 : q.1 = i := by
    rcases hqi with h | h
    · exact h.symm
    · exact False.elim (hi (Finset.mem_image.mpr ⟨q,hq,h.symm⟩))
  have hqord := M.ordered q hq
  rw [hq1] at hqord
  have hpq : p ≠ q := by intro h; apply hpi; exact (congrArg Prod.fst h).trans hq1
  have hqj : q.2 ≠ j := by
    intro h
    exact (M.disjoint p hp q hq hpq).2.2.2 (hpj'.trans h.symm)
  have hqj' : j < q.2 := by
    rcases lt_or_gt_of_ne hqj with h | h
    · exact False.elim (hgap q.2 (M.endpoints q hq).2 ⟨hqord,h⟩)
    · exact h
  exact False.elim (M.noCross p hp q hq ⟨by rwa [hq1],by rwa [hq1,hpj'],by rwa [hpj']⟩)

theorem adjacent_left_only_local (M : BracketMatching S) {i j : α}
    (hjS : j ∈ S) (hij : i < j) (hgap : ∀ z ∈ S, ¬ (i < z ∧ z < j))
    (hi : i ∈ M.lefts) (hj : j ∉ M.lefts) : (i,j) ∈ M.arcs := by
  obtain ⟨p,hp,hpi⟩ := Finset.mem_image.mp hi
  have hpi' : p.1 = i := hpi
  have hpord := M.ordered p hp
  rw [hpi'] at hpord
  by_cases hpj : p.2 = j
  · have h : p = (i,j) := Prod.ext hpi' hpj
    rwa [← h]
  have hpj' : j < p.2 := by
    rcases lt_or_gt_of_ne hpj with h | h
    · exact False.elim (hgap p.2 (M.endpoints p hp).2 ⟨hpord,h⟩)
    · exact h
  obtain ⟨q,hq,hqj⟩ := M.interior p hp j hjS (by rwa [hpi']) hpj'
  have hq2 : q.2 = j := by
    rcases hqj with h | h
    · exact False.elim (hj (Finset.mem_image.mpr ⟨q,hq,h.symm⟩))
    · exact h.symm
  have hiR : i ∉ M.rights := fun h =>
    (Finset.disjoint_left.mp M.lefts_disjoint_rights) hi h
  exact adjacent_right_only_local M (M.lefts_sub hi) hij hgap
      (Finset.mem_image.mpr ⟨q,hq,hq2⟩) hiR

def removeAdjacent (M : BracketMatching S) {i j : α}
    (hpair : (i,j) ∈ M.arcs) : BracketMatching ((S.erase i).erase j) where
  arcs := M.arcs.erase (i,j)
  endpoints := by
    intro p hp
    obtain ⟨hne,hp'⟩ := Finset.mem_erase.mp hp
    have h := M.disjoint p hp' (i,j) hpair hne
    have hs := M.endpoints p hp'
    exact ⟨Finset.mem_erase.mpr ⟨h.2.1,Finset.mem_erase.mpr ⟨h.1,hs.1⟩⟩,
      Finset.mem_erase.mpr ⟨h.2.2.2,Finset.mem_erase.mpr ⟨h.2.2.1,hs.2⟩⟩⟩
  ordered := by intro p hp; exact M.ordered p (Finset.mem_of_mem_erase hp)
  disjoint := by
    intro p hp q hq hne
    exact M.disjoint p (Finset.mem_of_mem_erase hp) q (Finset.mem_of_mem_erase hq) hne
  noCross := by
    intro p hp q hq
    exact M.noCross p (Finset.mem_of_mem_erase hp) q (Finset.mem_of_mem_erase hq)
  interior := by
    intro p hp z hz h1 h2
    have hz' := Finset.mem_erase.mp hz
    have hz'' := Finset.mem_erase.mp hz'.2
    obtain ⟨q,hq,hzq⟩ := M.interior p (Finset.mem_of_mem_erase hp) z hz''.2 h1 h2
    have hne : q ≠ (i,j) := by
      intro he
      rw [he] at hzq
      exact hzq.elim hz''.1 hz'.1
    exact ⟨q,Finset.mem_erase.mpr ⟨hne,hq⟩,hzq⟩

@[simp] theorem removeAdjacent_lefts (M : BracketMatching S) {i j : α}
    (hpair : (i,j) ∈ M.arcs) : (M.removeAdjacent hpair).lefts = M.lefts.erase i := by
  ext x
  simp only [lefts,removeAdjacent,Finset.mem_image,Finset.mem_erase]
  constructor
  · rintro ⟨p,⟨hne,hp⟩,rfl⟩
    exact ⟨(M.disjoint p hp (i,j) hpair hne).1,p,hp,rfl⟩
  · rintro ⟨hxi,p,hp,rfl⟩
    exact ⟨p,⟨fun h => hxi (congrArg Prod.fst h),hp⟩,rfl⟩

@[simp] theorem removeAdjacent_rights (M : BracketMatching S) {i j : α}
    (hpair : (i,j) ∈ M.arcs) : (M.removeAdjacent hpair).rights = M.rights.erase j := by
  ext x
  simp only [rights,removeAdjacent,Finset.mem_image,Finset.mem_erase]
  constructor
  · rintro ⟨p,⟨hne,hp⟩,rfl⟩
    exact ⟨(M.disjoint p hp (i,j) hpair hne).2.2.2,p,hp,rfl⟩
  · rintro ⟨hxj,p,hp,rfl⟩
    exact ⟨p,⟨fun h => hxj (congrArg Prod.snd h),hp⟩,rfl⟩

theorem add_removeAdjacent (M : BracketMatching S) {i j : α}
    (hi : i ∈ S) (hj : j ∈ S) (hij : i < j)
    (hgap : ∀ z ∈ S, ¬ (i < z ∧ z < j)) (hpair : (i,j) ∈ M.arcs) :
    addAdjacent hi hj hij hgap (M.removeAdjacent hpair) = M := by
  apply ext_arcs
  simp [addAdjacent,removeAdjacent,Finset.insert_erase hpair]

theorem remove_addAdjacent {i j : α}
    (hi : i ∈ S) (hj : j ∈ S) (hij : i < j)
    (hgap : ∀ z ∈ S, ¬ (i < z ∧ z < j))
    (M : BracketMatching ((S.erase i).erase j)) :
    (addAdjacent hi hj hij hgap M).removeAdjacent (Finset.mem_insert_self _ _) = M := by
  apply ext_arcs
  have hh : (i,j) ∉ M.arcs := by
    intro h
    have h' := (M.endpoints (i,j) h).1
    simp at h'
  simp [addAdjacent,removeAdjacent,hh]

end BracketMatching
end
end CapeZemel
