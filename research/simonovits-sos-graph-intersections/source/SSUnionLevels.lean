module
public import SSUnionGraphClass
public import SSUnionRamsey
public import Mathlib.Data.Nat.Prime.Infinite

@[expose] public section
namespace SSGraphIntersections.UnionCounterexample
open Finset
open scoped Classical

abbrev witnessCount (p : ℕ) := p^(p/100000+1)
abbrev groundCount (p : ℕ) := p*2^p

def CodeHyp : Prop := ∀ p : ℕ,Nat.Prime p→100000≤p→
  ∃ A : Fin (witnessCount p)→Finset (Fin (groundCount p)),
    DensityTemplate (witnessCount p) (groundCount p) A

lemma witness_le_two_pow (p:ℕ) (hp:100000≤p) : witnessCount p≤2^(p*p) := by
  have h : p/100000+1≤p := by omega
  calc
    witnessCount p≤p^p := Nat.pow_le_pow_right (by omega) h
    _≤(2^p)^p := Nat.pow_le_pow_left p.lt_two_pow_self.le p
    _=2^(p*p) := (pow_mul _ _ _).symm

/-- The chosen level remains tied to a genuinely large prime code.
This ensures the fixed classes have witnesses outrunning every power. -/
structure RichLevel (q:ℕ) extends LevelData q where
  p : ℕ
  prime : Nat.Prime p
  large : 100000≤p
  scale : q+2=groundCount p
  witness_card : N=witnessCount p

lemma rich_exists (hCode:CodeHyp) {q p : ℕ} (hp:Nat.Prime p) (hl:100000≤p)
    (hs:q+2=groundCount p) : Nonempty (RichLevel q) := by
  classical
  have hA : ∃ A : Fin (witnessCount p)→Finset (Fin (q+2)),
      DensityTemplate (witnessCount p) (q+2) A := by
    rw [hs]
    exact hCode p hp hl
  obtain ⟨A,hd⟩:=hA
  obtain ⟨col,hcol⟩:=finite_ramsey (witness_le_two_pow p hl) hl hs
  exact ⟨RichLevel.mk (LevelData.mk (witnessCount p) A hd col hcol) p hp hl hs rfl⟩

noncomputable def selectedLevels : Levels := fun q=>
  if h : Nonempty (RichLevel q) then some (Classical.choice h).toLevelData else none

lemma groundCount_injective : Function.Injective groundCount := by
  apply StrictMono.injective
  intro a b hab
  have ha : 0<2^a := by exact Nat.pow_pos (by decide)
  have hb := Nat.pow_le_pow_right (show 0<2 by decide) hab.le
  exact (Nat.mul_lt_mul_of_pos_right hab ha).trans_le (Nat.mul_le_mul_left b hb)

lemma selected_level_exists (hCode:CodeHyp) {q p:ℕ} (hp:Nat.Prime p) (hl:100000≤p) (hs:q+2=groundCount p) :
    ∃ D:LevelData q,selectedLevels q=some D∧D.N=witnessCount p := by
  classical
  have hr := rich_exists hCode hp hl hs
  let E : RichLevel q := Classical.choice hr
  have he : E.p=p := groundCount_injective (E.scale.symm.trans hs)
  refine ⟨E.toLevelData,?_,?_⟩
  · simp only [selectedLevels,dif_pos hr,E]
  · exact E.witness_card.trans (congrArg witnessCount he)

lemma template_injective {q:ℕ} (D:LevelData q) : Function.Injective D.A := by
  intro i j he
  by_contra hne
  have hlo := (D.density.row i).1
  have hhi := (D.density.pair i j hne).2
  have hl : label D.A i j=D.A i := by rw [label,←he,inter_self]
  rw [hl] at hhi
  omega

/-- Large union witness in the actual graph space at every selected
level. Individual rows are the full native graphs on the codewords,
not restricted to either allowed intersection class. -/
theorem level_union_family {q:ℕ} {D:LevelData q} (hD:selectedLevels q=some D) :
    ∃ F:Finset (Graph (14*q+22)),FamilyOK
      (OfGraphClass (nativeClass selectedLevels false∪nativeClass selectedLevels true)) F ∧
      F.card=D.N := by
  classical
  let e := (canonical q).toEmbedding
  let F:Finset (Graph (14*q+22)) := univ.image (fun i:Fin D.N=>realize e (D.A i))
  have hi : Function.Injective (fun i:Fin D.N=>realize e (D.A i)) :=
    (realize_injective e).comp (template_injective D)
  refine ⟨F,⟨?_,?_⟩,?_⟩
  · intro G hG
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hG
    exact realize_valid e _
  · intro G hG H hH hne
    obtain ⟨i,hi',rfl⟩:=mem_image.mp hG
    obtain ⟨j,hj',rfl⟩:=mem_image.mp hH
    have hij : i≠j := fun hh=>hne (by rw [hh])
    have hEmb : Embedded (realize e (D.A i)∩realize e (D.A j)) e (NativeRel (label D.A i j)) := by
      rw [realize_inter]
      exact realize_embedded e _
    apply ofClass_union.mpr
    cases hc:D.col (edge i j)
    · exact Or.inl (class_iff_allowed.mpr ⟨q,D,hD,i,j,hij,hc,e,hEmb⟩)
    · exact Or.inr (class_iff_allowed.mpr ⟨q,D,hD,i,j,hij,hc,e,hEmb⟩)
  · unfold F
    rw [card_image_of_injective _ hi]
    simp

end SSGraphIntersections.UnionCounterexample
