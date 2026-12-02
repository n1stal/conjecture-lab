module
public import CandidateOrder
public import CandidateExist
public import SmallAffine
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
@[expose] public section
namespace PlaneDeg.Plane
open scoped BigOperators
variable {P L:Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]
variable (G:Plane P L)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

instance (inf:Option L) : DecidablePred (active inf : L→Prop) :=
  fun l => inferInstanceAs (Decidable (inf ≠ some l))

private def ValidTagSum (inf:Option L) :=
  Unit ⊕ ({x:P // x∈G.visible inf} ⊕ ({l:L // active inf l} ⊕ {x:P // x∈G.visible inf}))

private def validTagEquiv (inf:Option L) :
    {t:Tag P L // G.tagValid inf t} ≃ G.ValidTagSum inf where
  toFun t := by
    rcases t with ⟨t,ht⟩
    cases t with
    | uniform => exact Sum.inl ()
    | loop x => exact Sum.inr (Sum.inl ⟨x,ht⟩)
    | line l => exact Sum.inr (Sum.inr (Sum.inl ⟨l,ht⟩))
    | coloop x => exact Sum.inr (Sum.inr (Sum.inr ⟨x,ht⟩))
  invFun s := by
    rcases s with _ | ⟨x,hx⟩ | ⟨l,hl⟩ | ⟨x,hx⟩
    · exact ⟨.uniform,trivial⟩
    · exact ⟨.loop x,hx⟩
    · exact ⟨.line l,hl⟩
    · exact ⟨.coloop x,hx⟩
  left_inv t := by rcases t with ⟨t,ht⟩; cases t <;> rfl
  right_inv s := by rcases s with ⟨⟩ | ⟨x,hx⟩ | ⟨l,hl⟩ | ⟨x,hx⟩ <;> rfl

theorem valid_tag_card (inf:Option L) :
    Nat.card {t:Tag P L // G.tagValid inf t} =
      1+2*(G.visible inf).card+(Finset.univ.filter fun l:L => active inf l).card := by
  classical
  rw [Nat.card_congr (G.validTagEquiv inf)]
  have hP : Nat.card {x:P//x∈G.visible inf}=(G.visible inf).card := by
    rw [Nat.card_eq_fintype_card]; simp
  have hL : Nat.card {l:L//active inf l}=(Finset.univ.filter fun l:L=>active inf l).card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have hU : Nat.card Unit=1 := by rw [Nat.card_eq_fintype_card,Fintype.card_unit]
  unfold ValidTagSum
  simp only [Nat.card_sum,hU,hP,hL]
  omega

theorem valid_degenerations_card {inf:Option L} (hv:G.valid inf) {M:Matroid P}
    (hclass:∀ N:Matroid P,maxBelow M N ↔ G.candidate inf N) :
    Nat.card {N:Matroid P//maxBelow M N} =
      1+2*(G.visible inf).card+(Finset.univ.filter fun l:L=>active inf l).card := by
  classical
  let F : {t:Tag P L//G.tagValid inf t} → {N:Matroid P//maxBelow M N} := fun t =>
    ⟨Classical.choose (G.tag_exists inf hv t.val t.property),
      (hclass _).mpr ⟨t.val,t.property,Classical.choose_spec (G.tag_exists inf hv t.val t.property)⟩⟩
  have hspec (t:{t:Tag P L//G.tagValid inf t}) : G.isTag inf t.val (F t).val :=
    Classical.choose_spec (G.tag_exists inf hv t.val t.property)
  have hinj : Function.Injective F := by
    intro t u he
    apply Subtype.ext
    by_contra hn
    obtain ⟨I,hI,hNI⟩ := G.tag_not_weaker hv t.val u.val t.property u.property hn
    have hi := ((hspec t).2 I).mpr hI
    rw [he] at hi
    exact hNI (((hspec u).2 I).mp hi)
  have hsurj : Function.Surjective F := by
    intro N
    obtain ⟨t,ht,hs⟩ := (hclass _).mp N.property
    refine ⟨⟨t,ht⟩,Subtype.ext ?_⟩
    apply Matroid.ext_indep ((hspec ⟨t,ht⟩).1.trans hs.1.symm)
    intro I _
    let J := (Set.toFinite I).toFinset
    have he : (J:Set P)=I := by simp [J]
    rw [←he,(hspec ⟨t,ht⟩).2 J,hs.2 J]
  rw [←Nat.card_congr (Equiv.ofBijective F ⟨hinj,hsurj⟩), G.valid_tag_card]

theorem affine_two_degenerations_card (l:L) (hq:G.q=2) {M:Matroid P}
    (hM:G.orig (some l) M) :
    Nat.card {N:Matroid P//maxBelow M N}=4 := by
  classical
  let F : {x:P//x∈G.visible (some l)} → {N:Matroid P//maxBelow M N} := fun x =>
    ⟨Classical.choose (G.tag_exists_all (some l) (.coloop x.val) x.property),
      (G.affine_two_classification l hq hM).mpr
         ⟨x.val,x.property,Classical.choose_spec (G.tag_exists_all (some l) (.coloop x.val) x.property)⟩⟩
  have hspec (x:{x:P//x∈G.visible (some l)}) : G.isTag (some l) (.coloop x.val) (F x).val :=
    Classical.choose_spec (G.tag_exists_all (some l) (.coloop x.val) x.property)
  have hinj : Function.Injective F := by
    intro x y he
    apply Subtype.ext
    by_contra hn
    let I := (G.visible (some l)).erase x.val
    have hc : I.card=3 := by simp [I,Finset.card_erase_of_mem x.property,G.visible_card,hq]
    have hne : I≠(G.visible (some l)).erase y.val := by
      intro he'
      have hyI : y.val∈I := Finset.mem_erase.mpr ⟨Ne.symm hn,y.property⟩
      exact (Finset.mem_erase.mp (he' ▸ hyI)).1 rfl
    have hi : (F y).val.Indep (I:Set P) := ((hspec y).2 I).mpr
      ((G.affine_two_coloop l hq y.property I).mpr ⟨Finset.erase_subset _ _,by omega,hne⟩)
    rw [←he] at hi
    exact ((G.affine_two_coloop l hq x.property I).mp (((hspec x).2 I).mp hi)).2.2 rfl
  have hsurj : Function.Surjective F := by
    intro N
    obtain ⟨x,hx,hs⟩ := (G.affine_two_classification l hq hM).mp N.property
    refine ⟨⟨x,hx⟩,Subtype.ext ?_⟩
    apply Matroid.ext_indep ((hspec ⟨x,hx⟩).1.trans hs.1.symm)
    intro I _
    let J := (Set.toFinite I).toFinset
    have he : (J:Set P)=I := by simp [J]
    rw [←he,(hspec ⟨x,hx⟩).2 J,hs.2 J]
  rw [←Nat.card_congr (Equiv.ofBijective F ⟨hinj,hsurj⟩),Nat.card_eq_fintype_card]
  simp [G.point_card,G.line_card,hq]

include G in
/-- The projective plane has equally many lines and points, via counting incident pairs. -/
theorem line_card_eq_point_card : Fintype.card L=Fintype.card P := by
  classical
  have he : (∑ l:L,(G.pts l).card) =
      ∑ x:P,(Finset.univ.filter fun l:L=>x∈G.pts l).card := by
    simp only [Finset.card_eq_sum_ones]
    calc
      (∑ l:L,∑ _x∈G.pts l,1) =
          ∑ l:L, ∑ x:P, if x∈G.pts l then 1 else 0 := by
            apply Finset.sum_congr rfl
            intro l _
            rw [←Finset.sum_filter]
            simp
      _ = ∑ x:P,∑ l:L,if x∈G.pts l then 1 else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x _
        rw [←Finset.sum_filter]
  simp only [G.line_card,G.through_card,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at he
  exact Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_succ _) he

theorem active_line_count (inf:Option L) :
    (Finset.univ.filter fun l:L=>active inf l).card =
      if inf.isSome then G.q^2+G.q else G.q^2+G.q+1 := by
  classical
  have hL := (G.line_card_eq_point_card.trans G.point_card)
  cases inf with
  | none => simp [hL]
  | some l =>
    have he : (Finset.univ.filter fun m:L=>active (some l) m) = Finset.univ.erase l := by ext m; simp
    rw [he,Finset.card_erase_of_mem (Finset.mem_univ l),Finset.card_univ,hL]
    simp

#print axioms valid_degenerations_card
#print axioms affine_two_degenerations_card
#print axioms active_line_count
end PlaneDeg.Plane
