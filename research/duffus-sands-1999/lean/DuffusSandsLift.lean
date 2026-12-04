module
public import DuffusSandsCharges

@[expose] public section
noncomputable section
namespace DuffusSands
open scoped BigOperators
universe u
variable {α : Type u} [Fintype α] [DecidableEq α] [PartialOrder α]
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false

/-- The complement of the minimal stratum, with induced order. -/
def nonmins (α : Type u) [Fintype α] [DecidableEq α] [PartialOrder α] : Finset α :=
  Finset.univ \ minima α

@[simp] lemma mem_nonmins {a : α} : a ∈ nonmins α ↔ a ∉ minima α := by
  simp [nonmins]

def LowerResid (K : Finset α) : Prop :=
  K ⊆ nonmins α ∧ ∀ ⦃x y : α⦄, x ∈ nonmins α → y ∈ K → x ≤ y → x ∈ K

def residualIdeals (α : Type u) [Fintype α] [DecidableEq α] [PartialOrder α] :
    Finset (Finset α) := by
  classical
  exact Finset.univ.powerset.filter LowerResid

@[simp] lemma mem_residualIdeals {K : Finset α} :
    K ∈ residualIdeals α ↔ LowerResid K := by
  classical
  simp [residualIdeals, Finset.mem_powerset]

def projectResid (I : Finset α) : Finset α := I \ minima α

def required (K : Finset α) : Finset α := by
  classical
  exact (minima α).filter (fun a => ∃ b ∈ K, a ≤ b)

@[simp] lemma mem_required {K : Finset α} {a : α} :
    a ∈ required K ↔ a ∈ minima α ∧ ∃ b ∈ K, a ≤ b := by
  classical
  simp only [required, Finset.mem_filter]

lemma required_sub (K : Finset α) : required K ⊆ minima α := by
  intro a ha
  exact (mem_required.mp ha).1

@[simp] lemma required_empty : required (∅ : Finset α) = ∅ := by
  ext a
  simp

lemma req_nonempty {K : Finset α} (_hK : LowerResid K) (hne : K.Nonempty) :
    (required K).Nonempty := by
  obtain ⟨b,hb⟩ := hne
  obtain ⟨a,ha,hab⟩ := min_below b
  exact ⟨a,mem_required.mpr ⟨ha,b,hb,hab⟩⟩

lemma project_valid {I : Finset α} (hI : Lower I) :
    LowerResid (projectResid I) := by
  constructor
  · intro x hx
    exact mem_nonmins.mpr (Finset.mem_sdiff.mp hx).2
  · intro x y hx hy hxy
    exact Finset.mem_sdiff.mpr ⟨hI (Finset.mem_sdiff.mp hy).1 hxy,mem_nonmins.mp hx⟩

lemma required_in_original {I : Finset α} (hI : Lower I) :
    required (projectResid I) ⊆ I := by
  intro a ha
  obtain ⟨_,b,hb,hab⟩ := mem_required.mp ha
  exact hI (Finset.mem_sdiff.mp hb).1 hab

lemma lift_lower {K T : Finset α} (hK : LowerResid K)
    (hT : T ⊆ minima α \ required K) :
    Lower (K ∪ required K ∪ T) := by
  intro x y hy hxy
  rcases Finset.mem_union.mp hy with hy | hy
  · rcases Finset.mem_union.mp hy with hy | hy
    · by_cases hmin : x∈minima α
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (mem_required.mpr ⟨hmin,y,hy,hxy⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (hK.2 (mem_nonmins.mpr hmin) hy hxy))
    · have he := mem_minima.mp ((required_sub K) hy) x hxy
      rw [he]
      exact Finset.mem_union_left _ (Finset.mem_union_right _ hy)
  · have he := mem_minima.mp ((Finset.mem_sdiff.mp (hT hy)).1) x hxy
    rw [he]
    exact Finset.mem_union_right _ hy

lemma lift_project {K T : Finset α} (hK : LowerResid K)
    (hT : T ⊆ minima α \ required K) :
    projectResid (K ∪ required K ∪ T) = K := by
  ext x
  by_cases hx : x∈minima α
  · have hn : x∉K := fun h => (mem_nonmins.mp (hK.1 h)) hx
    simp [projectResid,hx,hn]
  · have hr : x∉required K := fun h => hx (required_sub K h)
    have ht : x∉T := fun h => hx (Finset.mem_sdiff.mp (hT h)).1
    simp [projectResid,hx,hr,ht]

lemma lift_inverse {I : Finset α} (hI : Lower I) :
    projectResid I ∪ required (projectResid I) ∪
      (I ∩ (minima α \ required (projectResid I))) = I := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_union.mp hx with h | h
    · rcases Finset.mem_union.mp h with hp | hr
      · exact (Finset.mem_sdiff.mp hp).1
      · exact required_in_original hI hr
    · exact (Finset.mem_inter.mp h).1
  · intro hx
    by_cases hm : x ∈ minima α
    · by_cases hr : x ∈ required (projectResid I)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hr)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx,Finset.mem_sdiff.mpr ⟨hm,hr⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,hm⟩))

def liftWeight (K : Finset α) : ℕ := 2^((minima α).card - (required K).card)

lemma lift_count {K : Finset α} (hK : LowerResid K) :
    ((ideals α).filter (fun I => projectResid I=K)).card = liftWeight K := by
  classical
  let U := minima α \ required K
  have he : U.powerset.card = ((ideals α).filter (fun I => projectResid I=K)).card := by
    refine Finset.card_bij' (fun T _ => K ∪ required K ∪ T)
      (fun I _ => I ∩ U) ?_ ?_ ?_ ?_
    · intro T hT
      have ht : T⊆minima α\required K := Finset.mem_powerset.mp hT
      exact Finset.mem_filter.mpr ⟨mem_ideals.mpr (lift_lower hK ht),lift_project hK ht⟩
    · intro I hI
      exact Finset.mem_powerset.mpr Finset.inter_subset_right
    · intro T hT
      have ht := Finset.mem_powerset.mp hT
      ext x
      by_cases hx : x∈U
      · have hk : x∉K := fun h => (mem_nonmins.mp (hK.1 h)) (Finset.mem_sdiff.mp hx).1
        have hr := (Finset.mem_sdiff.mp hx).2
        simp [hx,hk,hr]
      · have hnt : x∉T := fun h => hx (ht h)
        simp [hx,hnt]
    · intro I hI
      have h := Finset.mem_filter.mp hI
      have hEq := lift_inverse (mem_ideals.mp h.1)
      rw [h.2] at hEq
      exact hEq
  rw [←he,Finset.card_powerset,Finset.card_sdiff_of_subset (required_sub K)]
  rfl

/-- Exact count of the original ideals from their nonminimal trace. -/
lemma count_lifts :
    (ideals α).card = ∑ K∈residualIdeals α, liftWeight K := by
  classical
  have he : (ideals α).card =
      ∑ K∈residualIdeals α, ((ideals α).filter (fun I=>projectResid I=K)).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro I hI
    exact mem_residualIdeals.mpr (project_valid (mem_ideals.mp hI))
  rw [he]
  apply Finset.sum_congr rfl
  intro K hK
  exact lift_count (mem_residualIdeals.mp hK)

lemma req_iff_surplus {I : Finset α} (hI : Lower I) {a : α} (ha : a∈minima α) :
    a∈required (projectResid I) ↔ I∈surplusIdeals a := by
  constructor
  · intro h
    obtain ⟨_,b,hb,hab⟩ := mem_required.mp h
    have hb' := Finset.mem_sdiff.mp hb
    have hne : a≠b := fun h => hb'.2 (h ▸ ha)
    exact mem_surplusIdeals.mpr ⟨hI,b,hb'.1,lt_of_le_of_ne hab hne⟩
  · intro h
    obtain ⟨_,b,hb,hab⟩ := mem_surplusIdeals.mp h
    exact mem_required.mpr ⟨ha,b,Finset.mem_sdiff.mpr ⟨hb,upper_nonminimal hab⟩,hab.le⟩

/-- Exact minimal surplus by summing the appropriate lift fibres. -/
lemma delta_lifts {a : α} (ha : a∈minima α) :
    delta a = ∑ K∈residualIdeals α, if a∈required K then liftWeight K else 0 := by
  classical
  let Q := (residualIdeals α).filter (fun K=>a∈required K)
  have he : delta a =
      ∑ K∈Q, ((surplusIdeals a).filter (fun I=>projectResid I=K)).card := by
    unfold delta
    apply Finset.card_eq_sum_card_fiberwise
    intro I hI
    have hl := (mem_surplusIdeals.mp hI).1
    exact Finset.mem_filter.mpr ⟨mem_residualIdeals.mpr (project_valid hl),
      (req_iff_surplus hl ha).mpr hI⟩
  have hF : ∀ K∈Q, ((surplusIdeals a).filter (fun I=>projectResid I=K)) =
      (ideals α).filter (fun I=>projectResid I=K) := by
    intro K hK
    ext I
    constructor
    · intro h
      have h' := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨mem_ideals.mpr (mem_surplusIdeals.mp h'.1).1,h'.2⟩
    · intro h
      have h' := Finset.mem_filter.mp h
      have hl := mem_ideals.mp h'.1
      have hr : a∈required (projectResid I) := h'.2.symm ▸ (Finset.mem_filter.mp hK).2
      exact Finset.mem_filter.mpr ⟨(req_iff_surplus hl ha).mp hr,h'.2⟩
  calc
    _ = ∑ K∈Q, ((surplusIdeals a).filter (fun I=>projectResid I=K)).card := he
    _ = ∑ K∈Q,liftWeight K := by
      apply Finset.sum_congr rfl
      intro K hK
      rw [hF K hK]
      exact lift_count (mem_residualIdeals.mp (Finset.mem_filter.mp hK).1)
    _ = _ := by unfold Q; rw [Finset.sum_filter]

/-- Exact upper-filter count of a nonminimal element. -/
lemma u_lifts {b : α} (hb : b∈nonmins α) :
    u b = ∑ K∈residualIdeals α, if b∈K then liftWeight K else 0 := by
  classical
  let Q := (residualIdeals α).filter (fun K=>b∈K)
  have he : u b =
      ∑ K∈Q, ((containing b).filter (fun I=>projectResid I=K)).card := by
    unfold u
    apply Finset.card_eq_sum_card_fiberwise
    intro I hI
    obtain ⟨hl,hi⟩ := mem_containing.mp hI
    exact Finset.mem_filter.mpr ⟨mem_residualIdeals.mpr (project_valid hl),
      Finset.mem_sdiff.mpr ⟨hi,mem_nonmins.mp hb⟩⟩
  have hF : ∀ K∈Q, ((containing b).filter (fun I=>projectResid I=K)) =
      (ideals α).filter (fun I=>projectResid I=K) := by
    intro K hK
    ext I
    constructor
    · intro h
      have h' := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨mem_ideals.mpr (mem_containing.mp h'.1).1,h'.2⟩
    · intro h
      have h' := Finset.mem_filter.mp h
      have hi : b∈projectResid I := h'.2.symm ▸ (Finset.mem_filter.mp hK).2
      exact Finset.mem_filter.mpr
        ⟨mem_containing.mpr ⟨mem_ideals.mp h'.1,(Finset.mem_sdiff.mp hi).1⟩,h'.2⟩
  calc
    _ = ∑ K∈Q, ((containing b).filter (fun I=>projectResid I=K)).card := he
    _ = ∑ K∈Q,liftWeight K := by
      apply Finset.sum_congr rfl
      intro K hK
      rw [hF K hK]
      exact lift_count (mem_residualIdeals.mp (Finset.mem_filter.mp hK).1)
    _ = _ := by unfold Q; rw [Finset.sum_filter]

lemma sum_delta_lifts :
    (∑ a∈minima α,delta a) =
      ∑ K∈residualIdeals α,(required K).card*liftWeight K := by
  classical
  calc
    _ = ∑ a∈minima α, ∑ K∈residualIdeals α, if a∈required K then liftWeight K else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      exact delta_lifts ha
    _ = ∑ K∈residualIdeals α, ∑ a∈minima α, if a∈required K then liftWeight K else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro K hK
      rw [← Finset.sum_filter]
      have he : (minima α).filter (fun a=>a∈required K)=required K := by
        ext a
        constructor
        · exact fun h => (Finset.mem_filter.mp h).2
        · exact fun h => Finset.mem_filter.mpr ⟨required_sub K h,h⟩
      rw [he]
      simp [nsmul_eq_mul]

/-- Elementary t·2^(r−t)≥r for 1≤t≤r. -/
lemma lift_charge_nat {r t : ℕ} (ht : 1≤t) (htr : t≤r) :
    r ≤ t*2^(r-t) := by
  have hpow : r-t+1 ≤ (2:ℕ)^(r-t) := by
    generalize r-t = n
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  have he : t*(r-t+1) = t*(r-t)+t := by rw [Nat.mul_add,Nat.mul_one]
  have hm : r-t ≤ t*(r-t) := by
    simpa using Nat.mul_le_mul_right (r-t) ht
  calc
    r ≤ t*(r-t+1) := by omega
    _ ≤ _ := Nat.mul_le_mul_left _ hpow

def nonemptyResiduals (α : Type u) [Fintype α] [DecidableEq α] [PartialOrder α] :
    Finset (Finset α) := by
  classical
  exact (residualIdeals α).filter Finset.Nonempty

lemma sum_delta_lower :
    (minima α).card*(nonemptyResiduals α).card ≤ ∑ a∈minima α,delta a := by
  classical
  rw [sum_delta_lifts]
  let f : Finset α→ℕ := fun K => (required K).card*liftWeight K
  have hsub : nonemptyResiduals α⊆residualIdeals α := Finset.filter_subset _ _
  calc
    _ = ∑ _K∈nonemptyResiduals α,(minima α).card := by simp [nsmul_eq_mul,Nat.mul_comm]
    _ ≤ ∑ K∈nonemptyResiduals α,f K := by
      apply Finset.sum_le_sum
      intro K hK
      have h := Finset.mem_filter.mp hK
      exact lift_charge_nat (Finset.card_pos.mpr (req_nonempty (mem_residualIdeals.mp h.1) h.2))
        (Finset.card_le_card (required_sub K))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

#print axioms lift_count
#print axioms delta_lifts
#print axioms sum_delta_lifts
#print axioms sum_delta_lower
end DuffusSands
end
