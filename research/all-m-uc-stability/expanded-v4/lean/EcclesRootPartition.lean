import EcclesCompressionBad

/-! Source-only actual rooted-family split: the assignment of one root
per nonempty original row is used solely to balance the two groups;
subfamilies then retain ALL rows rooted at any selected group member. -/
set_option linter.unusedSectionVars false

namespace EcclesDimensionFree
open Finset
open scoped BigOperators
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α]

private theorem natCast_sum (s : Finset α) (f : α→ℕ) :
    (Nat.cast (∑ i∈s,f i):ℝ)=∑ i∈s,(f i:ℝ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [Finset.sum_insert hi,Nat.cast_add,ih]

private theorem balanced_split (w : α→ℝ) (s : Finset α) (cap : ℝ)
    (hcap : 0≤cap) (hw : ∀ i∈s, 0≤w i ∧ w i≤cap) :
    ∃ J⊆s, (∑ i∈J,w i)≤(∑ i∈s\J,w i)+cap ∧
      (∑ i∈s\J,w i)≤(∑ i∈J,w i)+cap := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simpa using hcap,by simpa using hcap⟩
  | @insert i s hi ih=>
    obtain ⟨J,hJ,h₁,h₂⟩ := ih (fun j hj=>hw j (Finset.mem_insert_of_mem hj))
    have hiJ : i∉J := fun h=>hi (hJ h)
    have hiS : i∉s\J := fun h=>hi (Finset.mem_sdiff.mp h).1
    have hwi := hw i (Finset.mem_insert_self _ _)
    by_cases hcmp : (∑ j∈J,w j)≤(∑ j∈s\J,w j)
    · refine ⟨insert i J,Finset.insert_subset_insert i hJ,?_⟩
      have he : insert i s\insert i J=s\J := by
        ext j
        by_cases hj : j=i
        · subst j; simp [hi]
        · simp [Finset.mem_sdiff,Finset.mem_insert,hj]
      rw [he, Finset.sum_insert hiJ]
      constructor
      · simpa only [add_comm] using add_le_add hwi.2 hcmp
      · exact h₂.trans (add_le_add (le_add_of_nonneg_left hwi.1) le_rfl)
    · refine ⟨J,hJ.trans (Finset.subset_insert _ _),?_⟩
      have he : insert i s\J=insert i (s\J) := by
        ext j
        by_cases hj : j=i
        · subst j; simp [hiJ]
        · simp [Finset.mem_sdiff,Finset.mem_insert,hj]
      rw [he,Finset.sum_insert hiS]
      constructor
      · exact h₁.trans (add_le_add (le_add_of_nonneg_left hwi.1) le_rfl)
      · simpa only [add_comm] using add_le_add hwi.2 (le_of_not_ge hcmp)

def rootedBy (B : Family α) (J : Finset α) : Family α :=
  by classical exact B.filter (fun A=>A=∅ ∨ ∃ i∈J,RootAt B A i)

theorem rootedBy_subset (B : Family α) (J : Finset α) : rootedBy B J⊆B := by
  classical
  exact Finset.filter_subset _ _

theorem rootedBy_rooted (B : Family α) (J : Finset α) : SimplyRooted (rootedBy B J) := by
  classical
  intro A hA hne
  obtain ⟨_,hh⟩ := Finset.mem_filter.mp hA
  rcases hh with he|⟨i,hi,hr⟩
  · exact (hne.ne_empty he).elim
  · refine ⟨i,⟨hr.1,?_⟩⟩
    intro X hX hiX
    refine Finset.mem_filter.mpr ⟨hr.2 _ hX hiX,Or.inr ⟨i,hi,hiX,?_⟩⟩
    intro Y hY hiY
    exact hr.2 _ (hY.trans hX) hiY

theorem rootedBy_common_shadow (B : Family α) {J K : Finset α}
    (hJK : Disjoint J K) : ∀ A∈rootedBy B J,A∈rootedBy B K→FullShadow B A := by
  classical
  intro A hJ hK j hj
  rcases (Finset.mem_filter.mp hJ).2 with he|⟨r,hr,ha⟩
  · simp [he] at hj
  rcases (Finset.mem_filter.mp hK).2 with he|⟨s,hs,hb⟩
  · simp [he] at hj
  have hrs : r≠s := fun e=>(Finset.disjoint_left.mp hJK) hr (e.symm ▸ hs)
  by_cases h : r=j
  · exact hb.2 _ (Finset.erase_subset _ _)
      (Finset.mem_erase.mpr ⟨fun e=>hrs (h.trans e.symm),hb.1⟩)
  · exact ha.2 _ (Finset.erase_subset _ _) (Finset.mem_erase.mpr ⟨h,ha.1⟩)

structure RootSplit (B : Family α) (p : ℝ) where
  C : Family α
  E : Family α
  rootedC : SimplyRooted C
  rootedE : SimplyRooted E
  subC : C⊆B
  subE : E⊆B
  commonShadow : ∀ A∈C,A∈E→FullShadow B A
  a : ℕ
  b : ℕ
  a_le : a≤C.card
  b_le : b≤E.card
  empty : ℕ
  sum : (a:ℝ)+(b:ℝ)+(empty:ℝ)=B.card
  diff₁ : (a:ℝ)-(b:ℝ)≤p*B.card
  diff₂ : (b:ℝ)-(a:ℝ)≤p*B.card
  empty_le : empty≤(fullShadowRows B).card

/-- The greedy discrepancy pays no more than a single largest root
count. Every common row is a full-shadow row. -/
theorem actual_root_split (B : Family α) (p : ℝ) (hp : 0≤p)
    (hB : SimplyRooted B) (hR : ∀ i : α,((rootFamily B i).card:ℝ)≤p*B.card) :
    Nonempty (RootSplit B p) := by
  classical
  let R := B.erase ∅
  let u : ℕ := if (∅ : Finset α)∈B then 1 else 0
  have hcard : R.card+u=B.card := by
    by_cases he : (∅ : Finset α)∈B
    · simp only [R,u,ite_eq_left he]
      exact Finset.card_erase_add_one he
    · simp [R,u,he]
  have hu : u≤(fullShadowRows B).card := by
    by_cases he : (∅ : Finset α)∈B
    · simp only [u,ite_eq_left he]
      have hmem : (∅ : Finset α)∈fullShadowRows B := Finset.mem_filter.mpr ⟨he,by simp [FullShadow]⟩
      exact Finset.card_pos.mpr ⟨_,hmem⟩
    · simp [u,he]
  by_cases hr0 : R.Nonempty
  · have hα : Nonempty α := by
      obtain ⟨A,hA⟩ := hr0
      obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hA).1
      exact ⟨i⟩
    let root : Finset α→α := fun A => if hA : A∈R then Classical.choose
      (hB A (Finset.mem_erase.mp hA).2 (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hA).1))
      else Classical.choice hα
    have hroot : ∀ A∈R,RootAt B A (root A) := by
      intro A hA
      dsimp [root]
      rw [dite_eq_left hA]
      exact Classical.choose_spec (hB A (Finset.mem_erase.mp hA).2
        (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hA).1))
    let w : α→ℝ := fun i=>((R.filter (fun A=>root A=i)).card:ℝ)
    have hw : ∀i∈(univ : Finset α),0≤w i ∧ w i≤p*B.card := by
      intro i _
      refine ⟨Nat.cast_nonneg _,?_⟩
      apply le_trans _ (hR i)
      have hs : R.filter (fun A=>root A=i)⊆rootFamily B i := by
        intro A hA
        obtain ⟨hA,hri⟩ := Finset.mem_filter.mp hA
        exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hA).2,hri ▸ hroot A hA⟩
      dsimp [w]
      exact (Nat.cast_le (α:=ℝ)).mpr (Finset.card_le_card hs)
    obtain ⟨J,_,h₁,h₂⟩ := balanced_split w univ (p*B.card) (mul_nonneg hp (Nat.cast_nonneg _)) hw
    let K := (univ : Finset α)\J
    let A := R.filter (fun X=>root X∈J)
    let D := R.filter (fun X=>root X∈K)
    have hDJ : Disjoint J K := by
      rw [Finset.disjoint_left]
      exact fun _ hi hK=>(Finset.mem_sdiff.mp hK).2 hi
    have hs₁ : (∑i∈J,w i)=(A.card:ℝ) := by
      dsimp [w,A]
      simpa only [natCast_sum] using congrArg (fun n:ℕ=>(n:ℝ)) (Finset.sum_card_fiberwise_eq_card_filter R J root)
    have hs₂ : (∑i∈K,w i)=(D.card:ℝ) := by
      dsimp [w,D]
      simpa only [natCast_sum] using congrArg (fun n:ℕ=>(n:ℝ)) (Finset.sum_card_fiberwise_eq_card_filter R K root)
    change (∑i∈J,w i)≤(∑i∈K,w i)+p*B.card at h₁
    change (∑i∈K,w i)≤(∑i∈J,w i)+p*B.card at h₂
    rw [hs₁,hs₂] at h₁ h₂
    have hs : A.card+D.card=R.card := by
      have hd : D=R.filter (fun X=>root X∉J) := by
        ext X; simp [D,K,Finset.mem_sdiff]
      rw [hd]
      exact Finset.card_filter_add_card_filter_not _
    have hA : A⊆rootedBy B J := by
      intro X hX
      obtain ⟨hX,hi⟩ := Finset.mem_filter.mp hX
      exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hX).2,Or.inr ⟨root X,hi,hroot X hX⟩⟩
    have hD : D⊆rootedBy B K := by
      intro X hX
      obtain ⟨hX,hi⟩ := Finset.mem_filter.mp hX
      exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hX).2,Or.inr ⟨root X,hi,hroot X hX⟩⟩
    refine ⟨⟨_,_,rootedBy_rooted B J,rootedBy_rooted B K,rootedBy_subset B J,
      rootedBy_subset B K,rootedBy_common_shadow B hDJ,A.card,D.card,
      Finset.card_le_card hA,Finset.card_le_card hD,u,?_,?_,?_,hu⟩⟩
    · simpa only [Nat.cast_add] using congrArg (fun n:ℕ=>(n:ℝ)) (show A.card+D.card+u=B.card by omega)
    · exact sub_le_iff_le_add.mpr (by simpa only [add_comm] using h₁)
    · exact sub_le_iff_le_add.mpr (by simpa only [add_comm] using h₂)
  · have hz : R.card=0 := by simpa using Finset.not_nonempty_iff_eq_empty.mp hr0
    refine ⟨⟨∅,∅,by simp [SimplyRooted],by simp [SimplyRooted],by simp,by simp,
      by simp,0,0,by simp,by simp,u,?_,?_,?_,hu⟩⟩
    · have hh : u=B.card := by omega
      simp [hh]
    · simp only [Nat.cast_zero,sub_zero];exact mul_nonneg hp (Nat.cast_nonneg _)
    · simp only [Nat.cast_zero,sub_zero];exact mul_nonneg hp (Nat.cast_nonneg _)

#print axioms actual_root_split
end
end EcclesDimensionFree
