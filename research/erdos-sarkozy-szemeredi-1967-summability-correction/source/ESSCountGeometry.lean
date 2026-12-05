module
public import ESSBase

@[expose] public section
namespace ESS1967
open Finset BenkoskiErdos1974
open scoped Classical BigOperators
set_option maxHeartbeats 400000

lemma essBand_subset_prefix {T:ℕ} {Y:ℕ→ℕ} (hT:∀i,T<Y i)
    (hY:Monotone Y) {i j:ℕ} (hij:i≤j) :
    essBand T Y i ⊆ essPrefix T Y j := by
  intro p hp
  rcases essBand_mem hT hp with ⟨h1,h2,h3⟩
  exact essPrefix_mem_iff.mpr ⟨h1,h2.trans (hY hij),h3⟩

lemma essBand_disjoint_prefix {T:ℕ} {Y:ℕ→ℕ} (hY:Monotone Y)
    {i j:ℕ} (hij:i<j) : Disjoint (essPrefix T Y i) (essBand T Y j) := by
  cases j with
  | zero => omega
  | succ j =>
    apply Finset.disjoint_left.mpr
    intro p hp hq
    rw [essBand_succ] at hq
    exact (not_lt_of_ge ((essPrefix_mem hp).2.1.trans (hY (by omega)))) (primeWindow_members hq).1

lemma essBand_pair_disjoint {T:ℕ} {Y:ℕ→ℕ} (hT:∀i,T<Y i) (hY:Monotone Y)
    {i j:ℕ} (hij:i≠j) : Disjoint (essBand T Y i) (essBand T Y j) := by
  rcases lt_or_gt_of_ne hij with h|h
  · exact disjoint_of_subset_left (essBand_subset_prefix hT hY (le_refl i))
      (essBand_disjoint_prefix hY h)
  · exact (disjoint_of_subset_left (essBand_subset_prefix hT hY (le_refl j))
      (essBand_disjoint_prefix hY h)).symm

lemma ess_range_add_one (n:ℕ) : range (n+1)=insert n (range n):=by
  ext k
  simp only [mem_range,mem_insert]
  omega

lemma essPrefix_eq_biUnion {T:ℕ} {Y:ℕ→ℕ} (hT:∀i,T<Y i) (hY:Monotone Y)
    (j:ℕ) : essPrefix T Y j = (range (j+1)).biUnion (essBand T Y) := by
  induction j with
  | zero => simp [essBand_zero]
  | succ j ih =>
    rw [ess_range_add_one,Finset.biUnion_insert,←ih,union_comm,essPrefix_succ_union hT hY]

lemma essBand_exists {T:ℕ} {Y:ℕ→ℕ} (hT:∀i,T<Y i) (hY:Monotone Y)
    {j p:ℕ} (hp:p∈essPrefix T Y j) : ∃ i≤j,p∈essBand T Y i := by
  rw [essPrefix_eq_biUnion hT hY] at hp
  obtain ⟨i,hi,hpi⟩:=mem_biUnion.mp hp
  exact ⟨i,Nat.lt_succ_iff.mp (mem_range.mp hi),hpi⟩

lemma essCount_of_subset {P S:Finset ℕ} (h:S⊆P) : essCount P S=S.card := by
  simp [essCount,Finset.inter_eq_left.mpr h]

lemma essCount_restrict {P Q S:Finset ℕ} (h:P⊆Q) : essCount P (S∩Q)=essCount P S := by
  unfold essCount
  congr 1
  ext v
  simp only [mem_inter]
  constructor
  · rintro ⟨⟨h1,_⟩,h2⟩; exact ⟨h1,h2⟩
  · rintro ⟨h1,h2⟩; exact ⟨⟨h1,h h2⟩,h2⟩

lemma essHit_restrict {T:ℕ} {Y:ℕ→ℕ} (hT:∀i,T<Y i) (hY:Monotone Y)
    (m q j:ℕ) (S:Finset ℕ) :
    essHit T m q Y j (S∩essPrefix T Y j) ↔ essHit T m q Y j S := by
  have hc (i:ℕ) (hi:i≤j) :
      essCumulative T Y i (S∩essPrefix T Y j)=essCumulative T Y i S :=
    essCount_restrict (essPrefix_mono hY hi)
  have hb (i:ℕ) (hi:i≤j) :
      essBandCount T Y i (S∩essPrefix T Y j)=essBandCount T Y i S :=
    essCount_restrict (essBand_subset_prefix hT hY hi)
  unfold essHit essPast
  simp only [hc j le_rfl,hb j le_rfl]
  constructor <;> rintro ⟨⟨h1,h2⟩,h3,h4⟩
  · exact ⟨⟨fun i hi=>by simpa only [hc i hi.le] using h1 i hi,
      fun i hi=>by simpa only [hb i hi.le] using h2 i hi⟩,h3,h4⟩
  · exact ⟨⟨fun i hi=>by simpa only [hc i hi.le] using h1 i hi,
      fun i hi=>by simpa only [hb i hi.le] using h2 i hi⟩,h3,h4⟩

lemma essCross_restrict {T:ℕ} {Y:ℕ→ℕ} (hT:∀i,T<Y i) (hY:Monotone Y)
    (m q j:ℕ) (S:Finset ℕ) :
    essCross T m q Y j (S∩essPrefix T Y j) ↔ essCross T m q Y j S := by
  have hc (i:ℕ) (hi:i≤j) :
      essCumulative T Y i (S∩essPrefix T Y j)=essCumulative T Y i S :=
    essCount_restrict (essPrefix_mono hY hi)
  have hb (i:ℕ) (hi:i≤j) :
      essBandCount T Y i (S∩essPrefix T Y j)=essBandCount T Y i S :=
    essCount_restrict (essBand_subset_prefix hT hY hi)
  unfold essCross essPast
  simp only [hc j le_rfl,hb j le_rfl]
  constructor <;> rintro ⟨⟨h1,h2⟩,h3,h4⟩
  · exact ⟨⟨fun i hi=>by simpa only [hc i hi.le] using h1 i hi,
      fun i hi=>by simpa only [hb i hi.le] using h2 i hi⟩,h3,h4⟩
  · exact ⟨⟨fun i hi=>by simpa only [hc i hi.le] using h1 i hi,
      fun i hi=>by simpa only [hb i hi.le] using h2 i hi⟩,h3,h4⟩

lemma essCount_union_right {P Q S R:Finset ℕ} (hS:S⊆P) (hR:R⊆Q)
    (hd:Disjoint P Q) : (S∪R)∩Q=R := by
  ext p
  simp only [mem_inter,mem_union]
  constructor
  · rintro ⟨hp|hp,hq⟩
    · exact (Finset.disjoint_left.mp hd (hS hp) hq).elim
    · exact hp
  · intro hp; exact ⟨Or.inr hp,hR hp⟩

lemma essCount_union_left {P Q S R:Finset ℕ} (hS:S⊆P) (hR:R⊆Q)
    (hd:Disjoint P Q) : (S∪R)∩P=S := by
  rw [union_comm]
  exact essCount_union_right hR hS hd.symm

/-- The complete hit criterion is unchanged if one selected band is replaced
by another choice with exactly the same cardinality. -/
lemma essHit_band_card_congr {T:ℕ} {Y:ℕ→ℕ} (hT:∀i,T<Y i) (hY:Monotone Y)
    {m q i j:ℕ} (hij:i≤j) {S R R':Finset ℕ}
    (hS:S⊆essPrefix T Y j\essBand T Y i)
    (hR:R⊆essBand T Y i) (hR':R'⊆essBand T Y i)
    (he:R.card=R'.card) :
    essHit T m q Y j (S∪R) ↔ essHit T m q Y j (S∪R') := by
  have hdis : Disjoint S R := by
    apply Finset.disjoint_left.mpr
    intro p hp hpr
    exact (mem_sdiff.mp (hS hp)).2 (hR hpr)
  have hdis' : Disjoint S R' := by
    apply Finset.disjoint_left.mpr
    intro p hp hpr
    exact (mem_sdiff.mp (hS hp)).2 (hR' hpr)
  have aux (P:Finset ℕ) (hP:essBand T Y i⊆P ∨ Disjoint P (essBand T Y i)) :
      essCount P (S∪R)=essCount P (S∪R') := by
    unfold essCount
    rw [union_inter_distrib_right,union_inter_distrib_right,
      card_union_of_disjoint (hdis.mono inter_subset_left inter_subset_left),
      card_union_of_disjoint (hdis'.mono inter_subset_left inter_subset_left)]
    rcases hP with hP|hP
    · rw [inter_eq_left.mpr (hR.trans hP),inter_eq_left.mpr (hR'.trans hP),he]
    · have h1 : R∩P=∅ := disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_left hR hP.symm)
      have h2 : R'∩P=∅ := disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_left hR' hP.symm)
      rw [h1,h2]
  have hc (k:ℕ) : essCumulative T Y k (S∪R)=essCumulative T Y k (S∪R') := by
    apply aux
    by_cases h:i≤k
    · exact Or.inl (essBand_subset_prefix hT hY h)
    · exact Or.inr (essBand_disjoint_prefix hY (lt_of_not_ge h))
  have hb (k:ℕ) : essBandCount T Y k (S∪R)=essBandCount T Y k (S∪R') := by
    apply aux
    by_cases h:i=k
    · subst k; exact Or.inl (fun _ h=>h)
    · exact Or.inr (essBand_pair_disjoint hT hY (fun hh=>h hh.symm))
  unfold essHit essPast
  simp only [hc,hb]

lemma essCumulative_mono {T:ℕ} {Y:ℕ→ℕ} (hY:Monotone Y) (S:Finset ℕ)
    {i j:ℕ} (hij:i≤j) : essCumulative T Y i S≤essCumulative T Y j S := by
  unfold essCumulative essCount
  exact card_le_card (inter_subset_inter (fun _ h=>h) (essPrefix_mono hY hij))

end ESS1967
