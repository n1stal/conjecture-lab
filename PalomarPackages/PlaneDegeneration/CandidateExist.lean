module
public import Geometry
@[expose] public section
namespace PlaneDeg.Plane
variable {P L : Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]
variable (G : Plane P L) {inf : Option L}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

private lemma orig_empty : G.origIndep inf ∅ := by
  exact ⟨Finset.empty_subset _, Or.inl (by simp)⟩

private lemma orig_subset {I J : Finset P} (hJ : G.origIndep inf J) (hIJ:I⊆J) :
    G.origIndep inf I := by
  refine ⟨hIJ.trans hJ.1, ?_⟩
  have hc := Finset.card_le_card hIJ
  rcases hJ.2 with h | h
  · exact Or.inl (hc.trans h)
  · by_cases hi : I.card≤2
    · exact Or.inl hi
    · have he := Finset.eq_of_subset_of_card_le hIJ (by omega)
      simpa [he] using Or.inr h

private lemma orig_aug {I J : Finset P} (hi:G.origIndep inf I) (hj:G.origIndep inf J)
    (hc:I.card<J.card) : ∃ e∈J,e∉I ∧ G.origIndep inf (insert e I) := by
  have hJ3 : J.card≤3 := by rcases hj.2 with h|h <;> omega
  by_cases hI : I.card≤1
  · obtain ⟨e,he,heI⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    refine ⟨e,he,heI,?_,Or.inl ?_⟩
    · exact Finset.insert_subset_iff.mpr ⟨hj.1 he,hi.1⟩
    · rw [Finset.card_insert_of_notMem heI]; omega
  have hI2 : I.card=2 := by omega
  have hJc : J.card=3 := by omega
  obtain ⟨x,y,hxy,hIeq⟩ := Finset.card_eq_two.mp hI2
  obtain ⟨l,hl,hxl,hyl⟩ := G.join_slice (hi.1 (by simp [hIeq] : x∈I))
    (hi.1 (by simp [hIeq] : y∈I)) hxy
  have hjnot : ¬ J⊆G.slice inf l := by
    rcases hj.2 with h|h
    · omega
    · exact h.2 l hl
  obtain ⟨e,he,hel⟩ := Finset.not_subset.mp hjnot
  have heI : e∉I := by
    intro h; rw [hIeq] at h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl <;> contradiction
  refine ⟨e,he,heI,Finset.insert_subset_iff.mpr ⟨hj.1 he,hi.1⟩,Or.inr ⟨?_,?_⟩⟩
  · rw [Finset.card_insert_of_notMem heI,hI2]
  · intro m _ hm
    have hxm := hm (by simp [hIeq] : x∈insert e I)
    have hym := hm (by simp [hIeq] : y∈insert e I)
    have heq := G.unique_slice hxy hxl hyl hxm hym
    exact hel (heq.symm ▸ hm (Finset.mem_insert_self _ _))

theorem orig_exists_all (inf : Option L) : ∃ M:Matroid P,G.orig inf M := by
  let M' := IndepMatroid.ofFinset (G.visible inf : Set P) (G.origIndep inf)
    (G.orig_empty) (fun _ _ => G.orig_subset) (fun _ _ => G.orig_aug)
    (fun _ h => Finset.coe_subset.mpr h.1)
  refine ⟨M'.matroid,rfl,?_⟩
  intro I
  change M'.Indep (I : Set P) ↔ G.origIndep inf I
  dsimp only [M']
  simp only [IndepMatroid.ofFinset_indep]

theorem orig_exists (inf : Option L) (_hv:G.valid inf) : ∃ M:Matroid P,G.orig inf M :=
  G.orig_exists_all inf

private lemma insert_inter_of_mem {e:P} {I B:Finset P} (he:e∈B) :
    insert e I ∩ B = insert e (I∩B) := by ext x; simp; aesop
private lemma insert_inter_of_notMem {e:P} {I B:Finset P} (he:e∉B) :
    insert e I ∩ B = I∩B := by ext x; simp; aesop
private lemma insert_sdiff_of_mem {e:P} {I B:Finset P} (he:e∈B) :
    insert e I \ B = I\B := by ext x; simp; aesop
private lemma insert_sdiff_of_notMem {e:P} {I B:Finset P} (he:e∉B) :
    insert e I \ B = insert e (I\B) := by ext x; simp; aesop

private lemma caps_aug {B I J : Finset P} {a b:ℕ}
    (hi:(I∩B).card≤a ∧ (I\B).card≤b)
    (hj:(J∩B).card≤a ∧ (J\B).card≤b) (hc:I.card<J.card) :
    ∃ e∈J,e∉I ∧ ( (insert e I∩B).card≤a ∧ (insert e I\B).card≤b) := by
  have hi' := Finset.card_sdiff_add_card_inter I B
  have hj' := Finset.card_sdiff_add_card_inter J B
  by_cases h : (I∩B).card < (J∩B).card
  · obtain ⟨e,he,heI⟩ := Finset.exists_mem_notMem_of_card_lt_card h
    rcases Finset.mem_inter.mp he with ⟨heJ,heB⟩
    have hn : e∉I := fun he' => heI (Finset.mem_inter.mpr ⟨he',heB⟩)
    refine ⟨e,heJ,hn,?_⟩
    rw [insert_inter_of_mem heB, insert_sdiff_of_mem heB,Finset.card_insert_of_notMem heI]
    omega
  · have hs : (I\B).card<(J\B).card := by omega
    obtain ⟨e,he,heI⟩ := Finset.exists_mem_notMem_of_card_lt_card hs
    rcases Finset.mem_sdiff.mp he with ⟨heJ,heB⟩
    have hn : e∉I := fun he' => heI (Finset.mem_sdiff.mpr ⟨he',heB⟩)
    refine ⟨e,heJ,hn,?_⟩
    rw [insert_inter_of_notMem heB,insert_sdiff_of_notMem heB,Finset.card_insert_of_notMem heI]
    omega

private lemma pencil_aug {x:P} (hx:x∈G.visible inf) {I J:Finset P}
    (hI:I⊆G.visible inf) (_hJ:J⊆G.visible inf) (hxi:x∉I) (_hxj:x∉J)
    (hi:I.card≤2) (hj:J.card≤2)
    (hip:∀ y∈I,∀ z∈I,y≠z→¬G.collinear inf x y z)
    (hjp:∀ y∈J,∀ z∈J,y≠z→¬G.collinear inf x y z) (hc:I.card<J.card) :
    ∃ e∈J,e∉I ∧ (insert e I).card≤2 ∧
      ∀ y∈insert e I,∀ z∈insert e I,y≠z→¬G.collinear inf x y z := by
  by_cases h : I.card=0
  · have he := Finset.card_eq_zero.mp h
    subst I
    obtain ⟨e,he⟩ := Finset.card_pos.mp (by omega : 0<J.card)
    exact ⟨e,he,by simp,by simp,by simp⟩
  have hIc : I.card=1 := by omega
  obtain ⟨y,rfl⟩ := Finset.card_eq_one.mp hIc
  have hxy : x≠y := by simpa using hxi
  obtain ⟨l,_,hxl,hyl⟩ := G.join_slice hx (hI (by simp)) hxy
  have hJnot : ¬J⊆G.slice inf l := by
    intro hsub
    obtain ⟨a,b,hab,heq⟩ := Finset.card_eq_two.mp (by omega : J.card=2)
    exact hjp a (by simp [heq]) b (by simp [heq]) hab
        ⟨l,G.inactive_no_mem hxl,hxl,hsub (by simp [heq]),hsub (by simp [heq])⟩
  obtain ⟨e,he,hel⟩ := Finset.not_subset.mp hJnot
  have hey : e≠y := fun h => hel (h ▸ hyl)
  have hnc : ¬G.collinear inf x y e := by
    rintro ⟨m,_,hxm,hym,hem⟩
    exact hel ((G.unique_slice hxy hxl hyl hxm hym).symm ▸ hem)
  refine ⟨e,he,by simpa using hey,by simp [hey],?_⟩
  intro a ha b hb hab
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · contradiction
  · rintro ⟨m,hm,hx',he',hy'⟩
    exact hnc ⟨m,hm,hx',hy',he'⟩
  · exact hnc
  · contradiction

private lemma tag_empty (t:Tag P L) : G.tagIndep inf t ∅ := by
  cases t <;> simp [tagIndep,origIndep]
private lemma tag_subset (t:Tag P L) {I J:Finset P}
    (hJ:G.tagIndep inf t J) (hIJ:I⊆J) : G.tagIndep inf t I := by
  refine ⟨hIJ.trans hJ.1,?_⟩
  cases t with
  | uniform => exact (Finset.card_le_card hIJ).trans hJ.2
  | loop x => exact ⟨fun h => hJ.2.1 (hIJ h),G.orig_subset hJ.2.2 hIJ⟩
  | line l =>
    exact ⟨(Finset.card_le_card ((show I∩G.slice inf l ⊆ J∩G.slice inf l from fun _ hx => Finset.mem_inter.mpr ⟨hIJ (Finset.mem_inter.mp hx).1,(Finset.mem_inter.mp hx).2⟩))).trans hJ.2.1,
      (Finset.card_le_card (Finset.sdiff_subset_sdiff_left _ hIJ)).trans hJ.2.2⟩
  | coloop x =>
    have hh : I.erase x ⊆ J.erase x := by
      intro y hy
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1,hIJ (Finset.mem_erase.mp hy).2⟩
    exact ⟨(Finset.card_le_card hh).trans hJ.2.1,fun y hy z hz => hJ.2.2 y (hh hy) z (hh hz)⟩

private lemma tag_aug (t:Tag P L) (ht:G.tagValid inf t) {I J:Finset P}
    (hi:G.tagIndep inf t I) (hj:G.tagIndep inf t J) (hc:I.card<J.card) :
    ∃ e∈J,e∉I ∧ G.tagIndep inf t (insert e I) := by
  cases t with
  | uniform =>
    obtain ⟨e,he,heI⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    refine ⟨e,he,heI,Finset.insert_subset_iff.mpr ⟨hj.1 he,hi.1⟩,?_⟩
    change (insert e I).card≤2
    rw [Finset.card_insert_of_notMem heI]
    exact (Nat.succ_le_of_lt hc).trans hj.2
  | loop x =>
    obtain ⟨e,he,heI,he'⟩ := G.orig_aug hi.2.2 hj.2.2 hc
    refine ⟨e,he,heI,he'.1,?_,he'⟩
    simp only [Finset.mem_insert,not_or]
    exact ⟨fun h => hj.2.1 (h ▸ he),hi.2.1⟩
  | line l =>
    obtain ⟨e,he,heI,hcap⟩ := caps_aug hi.2 hj.2 hc
    exact ⟨e,he,heI,Finset.insert_subset_iff.mpr ⟨hj.1 he,hi.1⟩,hcap⟩
  | coloop x =>
    by_cases hx : x∈J ∧ x∉I
    · refine ⟨x,hx.1,hx.2,Finset.insert_subset_iff.mpr ⟨hj.1 hx.1,hi.1⟩,?_⟩
      change ((insert x I).erase x).card≤2 ∧ _
      rw [Finset.erase_insert hx.2]
      simpa [Finset.erase_eq_of_notMem hx.2] using hi.2
    have hless : (I.erase x).card<(J.erase x).card := by
      rw [Finset.card_erase_eq_ite,Finset.card_erase_eq_ite]
      split <;> split <;> grind
    obtain ⟨e,he,heI,hec,hep⟩ := G.pencil_aug ht
      (Finset.erase_subset _ _ |>.trans hi.1) (Finset.erase_subset _ _ |>.trans hj.1)
      (by simp) (by simp) hi.2.1 hj.2.1 hi.2.2 hj.2.2 hless
    have hex := (Finset.mem_erase.mp he).1
    have heJ := (Finset.mem_erase.mp he).2
    have heI' : e∉I := fun h => heI (Finset.mem_erase.mpr ⟨hex,h⟩)
    refine ⟨e,heJ,heI',Finset.insert_subset_iff.mpr ⟨hj.1 heJ,hi.1⟩,?_⟩
    change ((insert e I).erase x).card≤2 ∧ _
    rw [Finset.erase_insert_of_ne hex]
    exact ⟨hec,hep⟩

theorem tag_exists_all (inf : Option L) (t:Tag P L) (ht:G.tagValid inf t) :
    ∃ N:Matroid P,G.isTag inf t N := by
  let N' := IndepMatroid.ofFinset (G.visible inf : Set P) (G.tagIndep inf t)
    (G.tag_empty t) (fun _ _ => G.tag_subset t) (fun _ _ => G.tag_aug t ht)
    (fun _ h => Finset.coe_subset.mpr h.1)
  refine ⟨N'.matroid,rfl,?_⟩
  intro I
  change N'.Indep (I : Set P) ↔ G.tagIndep inf t I
  dsimp only [N']
  simp only [IndepMatroid.ofFinset_indep]

theorem tag_exists (inf : Option L) (_hv:G.valid inf) (t:Tag P L) (ht:G.tagValid inf t) :
    ∃ N:Matroid P,G.isTag inf t N := G.tag_exists_all inf t ht

#print axioms orig_exists
#print axioms tag_exists
end PlaneDeg.Plane
