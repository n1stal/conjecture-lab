module
public import KnillModel

/-!
Actual lattice of flats of the uniform rank-three matroid:
all subsets of size at most two, and the full ground set.
Its order is inclusion, meet is intersection, join is union closed up to
the full set as soon as more than two distinct points are present.
-/
@[expose] public section
noncomputable section

namespace KnillWeak
open scoped BigOperators Classical
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option maxHeartbeats 2500000

abbrev RankThree (n : ℕ) :=
  {A : Finset (Fin n) // A.card ≤ 2 ∨ A = Finset.univ}

def rankMeet {n : ℕ} (a b : RankThree n) : RankThree n :=
  ⟨a.val ∩ b.val,by
    rcases a.property with h | h
    · exact Or.inl ((Finset.card_le_card Finset.inter_subset_left).trans h)
    · simpa [h] using b.property⟩

def rankJoin {n : ℕ} (a b : RankThree n) : RankThree n :=
  if h : (a.val ∪ b.val).card ≤ 2 then ⟨a.val ∪ b.val,Or.inl h⟩
  else ⟨Finset.univ,Or.inr rfl⟩

instance rankLattice (n : ℕ) : Lattice (RankThree n) where
  le a b := a.val ⊆ b.val
  le_refl _ := Finset.Subset.rfl
  le_trans _ _ _ := Finset.Subset.trans
  le_antisymm a b hab hba := Subtype.ext (Finset.Subset.antisymm hab hba)
  sup := rankJoin
  le_sup_left a b := by
    change a.val ⊆ (rankJoin a b).val
    unfold rankJoin
    split
    · exact Finset.subset_union_left
    · exact Finset.subset_univ _
  le_sup_right a b := by
    change b.val ⊆ (rankJoin a b).val
    unfold rankJoin
    split
    · exact Finset.subset_union_right
    · exact Finset.subset_univ _
  sup_le a b c ha hb := by
    change a.val ⊆ c.val at ha
    change b.val ⊆ c.val at hb
    change (rankJoin a b).val ⊆ c.val
    have hu : a.val ∪ b.val ⊆ c.val := Finset.union_subset ha hb
    unfold rankJoin
    split
    · exact hu
    · rename_i h
      rcases c.property with hc | hc
      · exact False.elim (h ((Finset.card_le_card hu).trans hc))
      · rw [hc]
  inf := rankMeet
  inf_le_left a b := Finset.inter_subset_left
  inf_le_right a b := Finset.inter_subset_right
  le_inf a b c ha hb := Finset.subset_inter ha hb

instance rankBot (n : ℕ) : OrderBot (RankThree n) where
  bot := ⟨∅,Or.inl (by simp)⟩
  bot_le _ := Finset.empty_subset _

instance rankTop (n : ℕ) : OrderTop (RankThree n) where
  top := ⟨Finset.univ,Or.inr rfl⟩
  le_top _ := Finset.subset_univ _

@[simp] lemma rank_le {n : ℕ} (a b : RankThree n) :
    a ≤ b ↔ a.val ⊆ b.val := Iff.rfl

@[simp] lemma bot_val (n : ℕ) : (⊥ : RankThree n).val = ∅ := rfl
@[simp] lemma top_val (n : ℕ) : (⊤ : RankThree n).val = Finset.univ := rfl

def point {n : ℕ} (i : Fin n) : RankThree n :=
  ⟨{i},Or.inl (by simp)⟩

def pair {n : ℕ} (i j : Fin n) : RankThree n :=
  ⟨insert i {j},Or.inl (by
    exact (Finset.card_insert_le _ _).trans (by simp))⟩

@[simp] lemma point_val {n : ℕ} (i : Fin n) : (point i).val = {i} := rfl
@[simp] lemma pair_val {n : ℕ} (i j : Fin n) :
    (pair i j).val = insert i {j} := rfl

@[simp] lemma point_le_iff {n : ℕ} (i : Fin n) (a : RankThree n) :
    point i ≤ a ↔ i ∈ a.val := by
  simp [rank_le]

lemma top_not_irred {n : ℕ} (hn : 4 ≤ n) : ¬ JoinIrred (⊤ : RankThree n) := by
  intro h
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  let l : Fin n := ⟨2,by omega⟩
  have hij : i ≠ j := by intro he; have := congrArg Fin.val he; simp [i,j] at this
  have hil : i ≠ l := by intro he; have := congrArg Fin.val he; simp [i,l] at this
  have hjl : j ≠ l := by intro he; have := congrArg Fin.val he; simp [j,l] at this
  have hsup : point i ⊔ pair j l = (⊤ : RankThree n) := by
    apply Subtype.ext
    change (rankJoin (point i) (pair j l)).val = Finset.univ
    have hu : ((point i).val ∪ (pair j l).val).card = 3 := by
      rw [point_val,pair_val,Finset.singleton_union]
      simp [hij,hil,hjl]
    have hbad : ¬ ((point i).val ∪ (pair j l).val).card ≤ 2 := by omega
    rw [rankJoin,dite_eq_right hbad]
  rcases h (point i) (pair j l) hsup with ha | ha
  · have he := congrArg (fun x : RankThree n => x.val.card) ha
    simp at he
    omega
  · have he := congrArg (fun x : RankThree n => x.val.card) ha
    simp [hjl] at he
    omega

/-- Every source-convention join-irreducible is the bottom or a genuine
singleton atom. No other lattice element is eligible as a witness. -/
lemma classify_irred {n : ℕ} (hn : 4 ≤ n) (a : RankThree n)
    (ha : JoinIrred a) : a = ⊥ ∨ ∃ i : Fin n, a = point i := by
  by_cases hzero : a.val = ∅
  · exact Or.inl (Subtype.ext hzero)
  · right
    rcases a.property with hsmall | htop
    · obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hzero
      by_cases hone : a.val.card = 1
      · have hs : ({i} : Finset (Fin n)) ⊆ a.val := Finset.singleton_subset_iff.mpr hi
        have he : ({i} : Finset (Fin n)) = a.val := Finset.eq_of_subset_of_card_le hs (by simp [hone])
        exact ⟨i,Subtype.ext he.symm⟩
      · have htwo : a.val.card = 2 := by
          have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hzero)
          omega
        let b : RankThree n := ⟨a.val.erase i,Or.inl (by
          have hc := Finset.card_erase_of_mem hi
          omega)⟩
        have hun : b.val ∪ (point i).val = a.val := by
          ext j
          by_cases hj : j = i
          · subst j
            simp [b,hi]
          · simp [b,hj]
        have hsup : b ⊔ point i = a := by
          apply Subtype.ext
          change (rankJoin b (point i)).val = a.val
          have hcap : (b.val ∪ (point i).val).card ≤ 2 := by rw [hun]; exact hsmall
          rw [rankJoin,dite_eq_left hcap]
          exact hun
        rcases ha b (point i) hsup with hb | hp
        · have hba := congrArg (fun z : RankThree n => z.val.card) hb
          change (a.val.erase i).card = a.val.card at hba
          rw [Finset.card_erase_of_mem hi] at hba
          omega
        · exact ⟨i,hp.symm⟩
    · have he : a = (⊤ : RankThree n) := Subtype.ext htop
      rw [he] at ha
      exact False.elim (top_not_irred hn ha)

lemma rank_nontrivial {n : ℕ} (hn : 4 ≤ n) :
    Fintype.card (RankThree n) ≥ 2 := by
  have he : (⊥ : RankThree n) ≠ ⊤ := by
    intro h
    have hcard := congrArg (fun x : RankThree n => x.val.card) h
    simp at hcard
    omega
  let f : Bool → RankThree n := fun b => if b then ⊤ else ⊥
  have hf : Function.Injective f := by
    intro x y hxy
    cases x <;> cases y <;> simp_all [f]
  simpa using Fintype.card_le_of_injective f hf

#print axioms classify_irred
#print axioms rank_nontrivial
end KnillWeak
end
