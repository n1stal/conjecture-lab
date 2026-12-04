module
public import DuffusSandsScore
public import DuffusSandsSharpScalar

/-!
# Exact removal of a unique minimum

The reduction is an actual finite-poset operation. Every nonempty ideal
contains the unique minimum, and erasing it is a bijection with the ideals
of the induced subposet. The counts used in the exponential recurrence
are consequently exact, including for the empty remaining poset.
-/

@[expose] public section
noncomputable section
namespace DuffusSands
open scoped BigOperators
universe u
variable {α : Type u} [Fintype α] [DecidableEq α] [PartialOrder α]
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false

abbrev RemoveMin (a : α) := {b : α // b ≠ a}

lemma unique_min_le {a : α} (hm : minima α={a}) (b : α) : a≤b := by
  obtain ⟨c,hc,hcb⟩ := min_below b
  rw [hm,Finset.mem_singleton] at hc
  simpa only [hc] using hcb

lemma unique_min_mem {a : α} (hm : minima α={a}) : a∈minima α := by
  rw [hm]
  exact Finset.mem_singleton_self a

/-- A remaining ideal, with the removed point restored. -/
def addMin (a : α) (I : Finset (RemoveMin a)) : Finset α :=
  insert a (I.map (Function.Embedding.subtype (fun b => b ≠ a)))

/-- Erasing the minimum, with elements interpreted in the actual
induced subposet. -/
def stripMin (a : α) (I : Finset α) : Finset (RemoveMin a) :=
  I.subtype (fun b=>b≠a)

@[simp] lemma addMin_contains (a : α) (I : Finset (RemoveMin a)) : a∈addMin a I := by
  exact Finset.mem_insert_self _ _

@[simp] lemma addMin_mem_other (a : α) (I : Finset (RemoveMin a))
    (b : RemoveMin a) : (b:α)∈addMin a I ↔ b∈I := by
  constructor
  · intro h
    rcases Finset.mem_insert.mp h with he | hi
    · exact False.elim (b.property he)
    · obtain ⟨c,hc,he⟩ := Finset.mem_map.mp hi
      have h : c=b := Subtype.ext he
      simpa only [h] using hc
  · intro h
    exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨b,h,rfl⟩)

@[simp] lemma stripMin_mem (a : α) (I : Finset α) (b : RemoveMin a) :
    b∈stripMin a I ↔ (b:α)∈I := Finset.mem_subtype

lemma addMin_injective (a : α) : Function.Injective (addMin a) := by
  intro I J h
  ext b
  calc
    b∈I ↔ (b:α)∈addMin a I := (addMin_mem_other a I b).symm
    _ ↔ (b:α)∈addMin a J := by rw [h]
    _ ↔ b∈J := addMin_mem_other a J b

lemma addMin_lower {a : α} (ha : a∈minima α) {I : Finset (RemoveMin a)}
    (hI : Lower I) : Lower (addMin a I) := by
  intro x y hy hxy
  by_cases hx : x=a
  · subst x
    exact addMin_contains a I
  · by_cases hya : y=a
    · subst y
      exact False.elim (hx (mem_minima.mp ha x hxy))
    · let xx : RemoveMin a := ⟨x,hx⟩
      let yy : RemoveMin a := ⟨y,hya⟩
      have hyI : yy∈I := (addMin_mem_other a I yy).mp hy
      exact (addMin_mem_other a I xx).mpr (hI hyI hxy)

lemma stripMin_lower (a : α) {I : Finset α} (hI : Lower I) :
    Lower (stripMin a I) := by
  intro x y hy hxy
  exact (stripMin_mem a I x).mpr
    (hI ((stripMin_mem a I y).mp hy) hxy)

lemma addMin_strip {a : α} {I : Finset α} (ha : a∈I) :
    addMin a (stripMin a I) = I := by
  ext x
  by_cases hx : x=a
  · subst x
    exact iff_of_true (addMin_contains a _) ha
  · let xx : RemoveMin a := ⟨x,hx⟩
    exact (addMin_mem_other a (stripMin a I) xx).trans (stripMin_mem a I xx)

lemma unique_ideal_has_min {a : α} (hm : minima α={a}) {I : Finset α}
    (hl : Lower I) (hn : I.Nonempty) : a∈I := by
  obtain ⟨b,hb⟩ := hn
  exact hl hb (unique_min_le hm b)

/-- Exact family decomposition: the empty ideal, and the image of
all ideals of the induced subposet. -/
lemma unique_ideals_image {a : α} (hm : minima α={a}) :
    ideals α = insert ∅ ((ideals (RemoveMin a)).image (addMin a)) := by
  classical
  ext I
  constructor
  · intro hI
    by_cases h : I=∅
    · exact Finset.mem_insert.mpr (Or.inl h)
    · have hl := mem_ideals.mp hI
      have ha := unique_ideal_has_min hm hl (Finset.nonempty_iff_ne_empty.mpr h)
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr
        ⟨stripMin a I,mem_ideals.mpr (stripMin_lower a hl),addMin_strip ha⟩))
  · intro hI
    rcases Finset.mem_insert.mp hI with rfl | h
    · exact mem_ideals.mpr (by intro _ _ h; simp at h)
    · obtain ⟨J,hJ,rfl⟩ := Finset.mem_image.mp h
      exact mem_ideals.mpr (addMin_lower (unique_min_mem hm) (mem_ideals.mp hJ))

lemma empty_not_addMin_image (a : α) :
    (∅:Finset α)∉(ideals (RemoveMin a)).image (addMin a) := by
  intro h
  obtain ⟨J,_,he⟩ := Finset.mem_image.mp h
  have ha := addMin_contains a J
  rw [he] at ha
  simpa using ha

lemma unique_ideals_card {a : α} (hm : minima α={a}) :
    (ideals α).card = (ideals (RemoveMin a)).card+1 := by
  rw [unique_ideals_image hm,Finset.card_insert_of_notMem (empty_not_addMin_image a),
    Finset.card_image_of_injective _ (addMin_injective a)]

lemma unique_min_containing {a : α} (hm : minima α={a}) :
    containing a=(ideals (RemoveMin a)).image (addMin a) := by
  classical
  ext I
  constructor
  · intro h
    obtain ⟨hl,ha⟩ := mem_containing.mp h
    exact Finset.mem_image.mpr
      ⟨stripMin a I,mem_ideals.mpr (stripMin_lower a hl),addMin_strip ha⟩
  · intro h
    obtain ⟨J,hJ,rfl⟩ := Finset.mem_image.mp h
    exact mem_containing.mpr
      ⟨addMin_lower (unique_min_mem hm) (mem_ideals.mp hJ),addMin_contains a J⟩

lemma unique_min_u {a : α} (hm : minima α={a}) :
    u a=(ideals (RemoveMin a)).card := by
  unfold u
  rw [unique_min_containing hm,Finset.card_image_of_injective _ (addMin_injective a)]

lemma unique_other_containing {a : α} (hm : minima α={a}) (b : RemoveMin a) :
    containing (b:α)=(containing b).image (addMin a) := by
  classical
  ext I
  constructor
  · intro h
    obtain ⟨hl,hb⟩ := mem_containing.mp h
    have ha := unique_ideal_has_min hm hl ⟨(b:α),hb⟩
    exact Finset.mem_image.mpr
      ⟨stripMin a I,mem_containing.mpr
        ⟨stripMin_lower a hl,(stripMin_mem a I b).mpr hb⟩,addMin_strip ha⟩
  · intro h
    obtain ⟨J,hJ,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hl,hb⟩ := mem_containing.mp hJ
    exact mem_containing.mpr
      ⟨addMin_lower (unique_min_mem hm) hl,(addMin_mem_other a J b).mpr hb⟩

lemma unique_other_u {a : α} (hm : minima α={a}) (b : RemoveMin a) :
    u (b:α)=u b := by
  unfold u
  rw [unique_other_containing hm b,Finset.card_image_of_injective _ (addMin_injective a)]

/-- Every finite poset, even the empty one, has at least one ideal
more than its number of points (empty and distinct principal ideals). -/
lemma ideal_count_ge_card_succ (β : Type u) [Fintype β] [DecidableEq β] [PartialOrder β] :
    Fintype.card β+1 ≤ (ideals β).card := by
  classical
  let S : Finset (Finset β) := Finset.univ.image lowerCone
  have hn : (∅:Finset β)∉S := by
    intro h
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp h
    have hh : x∈lowerCone x := mem_lowerCone.mpr le_rfl
    rw [hx] at hh
    simpa using hh
  have hsub : insert ∅ S⊆ideals β := by
    intro I h
    rcases Finset.mem_insert.mp h with rfl | hi
    · exact mem_ideals.mpr (by intro _ _ h; simp at h)
    · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
      exact mem_ideals.mpr (lowerCone_lower x)
  have he : (insert ∅ S).card=Fintype.card β+1 := by
    rw [Finset.card_insert_of_notMem hn]
    unfold S
    rw [Finset.card_image_of_injective _ lowerCone_injective,Finset.card_univ]
  rw [←he]
  exact Finset.card_le_card hsub

lemma removeMin_card (a : α) : Fintype.card (RemoveMin a)+1=Fintype.card α := by
  classical
  have he := Fintype.card_subtype_compl (fun b : α => b=a)
  rw [Fintype.card_subtype_eq] at he
  change Fintype.card (RemoveMin a)=Fintype.card α-1 at he
  let : Nonempty α := ⟨a⟩
  have h := Fintype.card_pos (α := α)
  omega

lemma unique_min_removed_bound {a : α} (hm : minima α={a}) :
    Fintype.card (RemoveMin a)≤(ideals α).card-2 := by
  have h := ideal_count_ge_card_succ (RemoveMin a)
  have he := unique_ideals_card hm
  omega

lemma score_remove_split (q : ℝ) (a : α) :
    score q α = q^(exponent a)+ ∑ b : RemoveMin a,q^(exponent (b:α)) := by
  classical
  have hm : (Finset.univ : Finset (RemoveMin a)).map
      (Function.Embedding.subtype (fun b : α => b≠a)) =
        (Finset.univ : Finset α).erase a := by
    rw [Finset.univ_map_subtype]
    ext b
    simp
  unfold score
  calc
    _ = q^(exponent a)+ ∑ b∈(Finset.univ : Finset α).erase a,q^(exponent b) := by
      rw [add_comm,Finset.sum_erase_add _ _ (Finset.mem_univ a)]
    _ = _ := by
      rw [←hm,Finset.sum_map]
      rfl

/-- The exact one-minimum recurrence used by the all-cardinality
strong induction. -/
lemma score_unique_min (q : ℝ) (hq : 0<q) {a : α} (hm : minima α={a}) :
    score q α =
      q^((ideals α).card-2)+score q (RemoveMin a)/q := by
  have hcard := unique_ideals_card hm
  have hcount := ideal_count_ge_card_succ (RemoveMin a)
  have he : exponent a = (((ideals α).card-2:ℕ):ℤ) := by
    unfold exponent
    rw [unique_min_u hm]
    omega
  have hf (b : RemoveMin a) : exponent (b:α)=exponent b-1 := by
    unfold exponent
    rw [unique_other_u hm b,hcard]
    push_cast
    ring
  rw [score_remove_split q a,he,zpow_natCast]
  congr 1
  calc
    (∑ b : RemoveMin a,q^(exponent (b:α))) =
        ∑ b : RemoveMin a,q^(exponent b-1) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [hf]
    _ = ∑ b : RemoveMin a,q^(exponent b)/q := by
      apply Finset.sum_congr rfl
      intro b _
      rw [zpow_sub₀ hq.ne',zpow_one]
    _ = _ := by simp only [div_eq_mul_inv, score, Finset.sum_mul]

#print axioms unique_ideals_card
#print axioms unique_other_u
#print axioms removeMin_card
#print axioms unique_min_removed_bound
#print axioms score_unique_min
end DuffusSands
end
