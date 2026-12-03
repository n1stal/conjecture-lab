import BranchAmplifyWF
open scoped BigOperators
noncomputable section
namespace FranklJoinImage
variable {I V : Type} [Fintype I] [DecidableEq I] [DecidableEq V]

def cross (W : I → Finset (Finset V)) (S : Finset I) : Finset (Finset V) :=
  (Finset.univ : Finset (∀ i, ↥(W i))).image (fun a => S.biUnion fun i => (a i).val)

theorem mem_cross {W : I→Finset (Finset V)} {S : Finset I} {X : Finset V} :
    X ∈ cross W S ↔ ∃ a : ∀ i, ↥(W i), S.biUnion (fun i => (a i).val)=X := by
  simp [cross]

theorem cross_nonempty (W : I→Finset (Finset V)) (hne : ∀ i, (W i).Nonempty) (S : Finset I) :
    (cross W S).Nonempty := by
  let a (i : I) : ↥(W i) := ⟨(hne i).choose,(hne i).choose_spec⟩
  exact ⟨_, mem_cross.mpr ⟨a,rfl⟩⟩

theorem cross_single (W : I→Finset (Finset V)) (hne : ∀ i, (W i).Nonempty) (i : I) :
    cross W {i} = W i := by
  ext A
  rw [mem_cross]
  simp only [Finset.singleton_biUnion]
  constructor
  · rintro ⟨a,rfl⟩; exact (a i).property
  · intro h
    let a (j : I) : ↥(W j) := if e : j=i then ⟨A,e.symm ▸ h⟩
      else ⟨(hne j).choose,(hne j).choose_spec⟩
    refine ⟨a,?_⟩; simp [a]

theorem cross_union (W : I→Finset (Finset V))
    (huc : ∀ i, FranklWeighted.UnionClosed (W i))
    (S T : Finset I) {X Y : Finset V} (hx : X∈cross W S) (hy : Y∈cross W T) :
    X∪Y∈cross W (S∪T) := by
  obtain ⟨a,rfl⟩ := mem_cross.mp hx
  obtain ⟨b,rfl⟩ := mem_cross.mp hy
  let z (i : I) : ↥(W i) :=
    if hi : i∈S then if hj : i∈T then ⟨(a i).val∪(b i).val,huc i _ (a i).property _ (b i).property⟩ else a i
    else b i
  apply mem_cross.mpr ⟨z,?_⟩
  ext x
  simp only [Finset.mem_biUnion,Finset.mem_union]
  constructor
  · rintro ⟨i,hST,hx⟩
    by_cases hs : i∈S <;> by_cases ht : i∈T
    · simp [z,hs,ht] at hx
      exact hx.elim (fun h => Or.inl ⟨i,hs,h⟩) (fun h => Or.inr ⟨i,ht,h⟩)
    · exact Or.inl ⟨i,hs,by simpa [z,hs,ht] using hx⟩
    · exact Or.inr ⟨i,ht,by simpa [z,hs] using hx⟩
    · tauto
  · rintro (⟨i,hi,hx⟩ | ⟨i,hi,hx⟩)
    · refine ⟨i,Or.inl hi,?_⟩
      by_cases ht : i∈T <;> simp [z,hi,ht,hx]
    · refine ⟨i,Or.inr hi,?_⟩
      by_cases hs : i∈S <;> simp [z,hi,hs,hx]

theorem upper_stable (H : Finset (Finset V)) (hH : FranklWeighted.UnionClosed H)
    (B : Finset V) (W : Finset (Finset V)) (hW : UpperIn (maskImage H B) W)
    {X A : Finset V} (hx : X∈W) (ha : A∈H) : X∪A∈W := by
  have h : X∪A ∈ maskImage H B := by
    obtain ⟨D,hd,e⟩ := mem_maskImage.mp (hW.1 hx)
    exact mem_maskImage.mpr ⟨D∪A,hH _ hd _ ha,by rw [←e]; ac_rfl⟩
  exact hW.2 X hx _ h Finset.subset_union_left

theorem cross_rank_le (H : Finset (Finset V)) (hH : FranklWeighted.UnionClosed H)
    (B : I→Finset V) (W : I→Finset (Finset V))
    (hW : ∀ i, UpperIn (maskImage H (B i)) (W i))
    (S : Finset I) {i : I} (hi : i∈S) : (cross W S).card ≤ (W i).card := by
  classical
  suffices h : cross W S ⊆ (W i).image (fun X => X ∪ (S.erase i).biUnion B) from
    (Finset.card_le_card h).trans Finset.card_image_le
  intro X hx
  obtain ⟨a,rfl⟩ := mem_cross.mp hx
  have ha : ∀ j : I, ∃ A∈H, A∪B j=(a j).val :=
    fun j => mem_maskImage.mp ((hW j).1 (a j).prop)
  choose A hA he using ha
  have hU (T : Finset I) : (a i).val ∪ T.biUnion A ∈ W i := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert j T hj ih =>
      have hh := upper_stable H hH (B i) (W i) (hW i) ih (hA j)
      rw [Finset.biUnion_insert]
      convert hh using 1
      ac_rfl
  refine Finset.mem_image.mpr ⟨_,hU (S.erase i),?_⟩
  ext x
  simp only [Finset.mem_union,Finset.mem_biUnion,Finset.mem_erase]
  constructor
  · rintro ((hx | ⟨j,hj,hx⟩) | ⟨j,hj,hx⟩)
    · exact ⟨i,hi,hx⟩
    · exact ⟨j,hj.2,by rw [←he j]; exact Finset.mem_union_left _ hx⟩
    · exact ⟨j,hj.2,by rw [←he j]; exact Finset.mem_union_right _ hx⟩
  · rintro ⟨j,hj,hx⟩
    by_cases eq : j=i
    · subst j; exact Or.inl (Or.inl hx)
    · rw [←he j,Finset.mem_union] at hx
      rcases hx with hx|hx
      · exact Or.inl (Or.inr ⟨j,⟨eq,hj⟩,hx⟩)
      · exact Or.inr ⟨j,⟨eq,hj⟩,hx⟩

theorem cross_marker [Fintype V] (W : I→Finset (Finset V))
    (hne : ∀ i, (W i).Nonempty) (S : Finset I) {i : I} (hi : i∈S)
    (hmark : W i = {Finset.univ}) : cross W S = {Finset.univ} := by
  ext X
  simp only [Finset.mem_singleton]
  constructor
  · intro h
    obtain ⟨a,rfl⟩ := mem_cross.mp h
    apply Finset.eq_univ_iff_forall.mpr
    intro x
    have hh : (a i).val = Finset.univ := Finset.mem_singleton.mp
      (Eq.mp (congrArg (fun R : Finset (Finset V) => (a i).val∈R) hmark) (a i).prop)
    exact Finset.mem_biUnion.mpr ⟨i,hi,by simp [hh]⟩
  · intro e; subst X
    obtain ⟨X,hX⟩ := cross_nonempty W hne S
    have h : X=Finset.univ := by
      obtain ⟨a,rfl⟩ := mem_cross.mp hX
      apply Finset.eq_univ_iff_forall.mpr
      intro x
      have hh : (a i).val = Finset.univ := Finset.mem_singleton.mp
        (Eq.mp (congrArg (fun R : Finset (Finset V) => (a i).val∈R) hmark) (a i).prop)
      exact Finset.mem_biUnion.mpr ⟨i,hi,by simp [hh]⟩
    simpa [h] using hX

#print axioms cross_union
#print axioms cross_rank_le
#print axioms cross_marker
end FranklJoinImage
