module
public import GerlingModel
@[expose] public section
namespace Gerling
open Classical Finset
noncomputable section
set_option linter.unusedSectionVars false
variable {n:ℕ}(G:Graph n)(y z:ℕ)

def selected (f:Fin n→Colour y z):Finset (Fin n) :=
  univ.filter fun i => (f i).isLeft

theorem mem_selected (f:Fin n→Colour y z)(i:Fin n) :
    i∈selected y z f ↔ ∃ c:Fin y,f i=Sum.inl c := by
  cases h:f i <;> simp [selected,h]

def leftColour (f:Fin n→Colour y z)(i:↥(selected y z f)):Fin y :=
  Classical.choose ((mem_selected y z f i.val).mp i.property)

theorem leftColour_spec (f:Fin n→Colour y z)(i:↥(selected y z f)):
    f i.val=Sum.inl (leftColour y z f i) :=
  Classical.choose_spec ((mem_selected y z f i.val).mp i.property)

theorem exists_right (f:Fin n→Colour y z)(i:↥((selected y z f)ᶜ)):
    ∃c:Fin z,f i.val=Sum.inr c := by
  have hn:i.val∉selected y z f:=mem_compl.mp i.property
  cases h:f i.val with
  | inl c=>exact False.elim (hn ((mem_selected y z f _).mpr ⟨c,h⟩))
  | inr c=>exact ⟨c,rfl⟩

def rightColour (f:Fin n→Colour y z)(i:↥((selected y z f)ᶜ)):Fin z :=
  Classical.choose (exists_right y z f i)

theorem rightColour_spec (f:Fin n→Colour y z)(i:↥((selected y z f)ᶜ)):
    f i.val=Sum.inr (rightColour y z f i) :=
  Classical.choose_spec (exists_right y z f i)

def splitColour :
    Colourings G y z → Σ S:Finset (Fin n), Special G S y × (↥Sᶜ→Fin z) := fun f =>
  ⟨selected y z f.val,⟨⟨leftColour y z f.val,by
    intro i j hij he
    exact f.property _ _ hij _ ⟨leftColour_spec y z f.val i,(leftColour_spec y z f.val j).trans (congrArg Sum.inl he.symm)⟩⟩,
      rightColour y z f.val⟩⟩

def combineColour :
    (Σ S:Finset (Fin n), Special G S y × (↥Sᶜ→Fin z))→Colourings G y z := fun a =>
  ⟨fun i=>if h:i∈a.1 then Sum.inl (a.2.1.val ⟨i,h⟩) else Sum.inr (a.2.2 ⟨i,mem_compl.mpr h⟩),by
    intro i j hij c hh
    by_cases hi:i∈a.1
    · by_cases hj:j∈a.1
      · have hi' : a.2.1.val ⟨i,hi⟩=c := by simpa [hi] using hh.1
        have hj' : a.2.1.val ⟨j,hj⟩=c := by simpa [hj] using hh.2
        exact a.2.1.property ⟨i,hi⟩ ⟨j,hj⟩ hij (hi'.trans hj'.symm)
      · simpa [hj] using hh.2
    · simpa [hi] using hh.1⟩

theorem split_combine_selected (a:Σ S:Finset (Fin n), Special G S y × (↥Sᶜ→Fin z)):
    selected y z (combineColour G y z a).val=a.1 := by
  apply Finset.ext
  intro i
  rw [mem_selected]
  by_cases hi:i∈a.1 <;> simp [combineColour,hi]

def colourSplitEquiv :
    Colourings G y z ≃ (Σ S:Finset (Fin n), Special G S y × (↥Sᶜ→Fin z)) where
  toFun:=splitColour G y z
  invFun:=combineColour G y z
  left_inv:=by
    intro f
    apply Subtype.ext
    funext i
    by_cases hi:i∈selected y z f.val
    · change (if h:i∈selected y z f.val then Sum.inl (leftColour y z f.val ⟨i,h⟩) else Sum.inr (rightColour y z f.val ⟨i,mem_compl.mpr h⟩))=f.val i
      rw [dite_eq_left hi]
      exact (leftColour_spec y z f.val ⟨i,hi⟩).symm
    · change (if h:i∈selected y z f.val then Sum.inl (leftColour y z f.val ⟨i,h⟩) else Sum.inr (rightColour y z f.val ⟨i,mem_compl.mpr h⟩))=f.val i
      rw [dite_eq_right hi]
      exact (rightColour_spec y z f.val ⟨i,mem_compl.mpr hi⟩).symm
  right_inv:=by
    intro a
    apply Sigma.ext (split_combine_selected G y z a)
    obtain ⟨S,c,o⟩:=a
    -- transport the dependent pair along the equality of chosen sets
    have hS:=split_combine_selected G y z ⟨S,c,o⟩
    generalize hP : combineColour G y z ⟨S,c,o⟩ = f at *
    have hLeft (i:Fin n)(hi:i∈S):f.val i=Sum.inl (c.val ⟨i,hi⟩):=by
      rw [←hP]
      simp [combineColour,hi]
    have hRight (i:Fin n)(hi:i∉S):f.val i=Sum.inr (o ⟨i,mem_compl.mpr hi⟩):=by
      rw [←hP]
      simp [combineColour,hi]
    change HEq ((splitColour G y z f).2) (c,o)
    cases hS
    apply heq_of_eq
    apply Prod.ext
    · apply Subtype.ext
      funext i
      exact Sum.inl.inj ((leftColour_spec y z f.val i).symm.trans (hLeft i.val i.property))
    · funext i
      exact Sum.inr.inj ((rightColour_spec y z f.val i).symm.trans (hRight i.val (mem_compl.mp i.property)))

local instance specialFinite (S:Finset (Fin n)) : Finite (Special G S y) := by
  unfold Special
  infer_instance

theorem colourCount_eq_sum :
    colourCount G y z=∑ S:Finset (Fin n),specialCount G S y * z^(n-S.card) := by
  unfold colourCount specialCount
  rw [Nat.card_congr (colourSplitEquiv G y z),Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro S _
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fin]
  rw [Nat.card_eq_fintype_card (α:=↥Sᶜ),Fintype.card_coe,Finset.card_compl,Fintype.card_fin]

theorem specialCount_zero_of_loop {S:Finset (Fin n)}(h:¬LoopfreeOn G S):
    specialCount G S y=0 := by
  unfold specialCount
  apply Nat.card_eq_zero.mpr
  left
  constructor
  intro f
  unfold LoopfreeOn at h
  push Not at h
  obtain ⟨i,hi,hii⟩:=h
  exact f.property ⟨i,hi⟩ ⟨i,hi⟩ (Bool.eq_true_of_not_eq_false hii) rfl

end
end Gerling
