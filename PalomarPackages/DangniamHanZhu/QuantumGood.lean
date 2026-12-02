module
public import QuantumExactRank

@[expose] public section
namespace QuantumCover
noncomputable section
open Finset
set_option linter.unusedSectionVars false
variable {d:ℕ}

def GoodProjection (O:DotIso (Site d)) : Prop :=
  ∀ i T,1000*min d T.card≤1000*projRank O i T+d

def BalancedEvent (O:DotIso (Site d)) (m:Setting (Site d)) (i j:Fin 3) : Prop :=
  i≠j ∧
  (changed m i).card≤2*d ∧
  1990*d≤1000*(changed m i).card ∧
  999*d≤1000*projRank O i (changed m i) ∧
  1000*compRank O i j (changed m i) (typeClass m j)≤10*d

def GoodBalanced (O:DotIso (Site d)) : Prop :=
  ∀ m i j,¬ BalancedEvent O m i j

theorem type_partition (m:Setting (Site d)) :
    (typeClass m 0).card+(typeClass m 1).card+(typeClass m 2).card=3*d := by
  have h01 : Disjoint (typeClass m 0) (typeClass m 1) := by
    rw [disjoint_left]
    intro v h0 h1
    have ha: m v=0:=by simpa using h0
    have hb: m v=1:=by simpa using h1
    omega
  have h012 : Disjoint (typeClass m 0 ∪ typeClass m 1) (typeClass m 2) := by
    rw [disjoint_left]
    intro v h h2
    have h2':m v=2:=by simpa using h2
    rcases mem_union.mp h with h0|h1
    · have ha:m v=0:=by simpa using h0
      omega
    · have ha:m v=1:=by simpa using h1
      omega
  have hU : typeClass m 0 ∪ typeClass m 1 ∪ typeClass m 2=univ := by
    ext v
    simp only [mem_union,mem_typeClass,mem_univ,iff_true]
    omega
  rw [←card_union_of_disjoint h01,←card_union_of_disjoint h012,hU,card_univ]
  simp [Site]

theorem changed_card_add (m:Setting (Site d)) (i:Fin 3) :
    (changed m i).card+(typeClass m i).card=3*d := by
  have hd : Disjoint (changed m i) (typeClass m i) := by
    rw [disjoint_left]
    intro v h1 h2
    exact (mem_changed _ _ _).mp h1 ((mem_typeClass _ _ _).mp h2)
  have hu : changed m i ∪ typeClass m i=univ := by
    ext v
    simp only [mem_union,mem_changed,mem_typeClass,mem_univ,iff_true]
    exact em (m v=i) |>.symm
  rw [←card_union_of_disjoint hd,hu,card_univ]
  simp [Site]

theorem dominant_type (m:Setting (Site d)) : ∃ i:Fin 3,(changed m i).card≤2*d := by
  have h:=type_partition m
  have h0:=changed_card_add m 0
  have h1:=changed_card_add m 1
  have h2:=changed_card_add m 2
  by_contra hn
  push Not at hn
  have h0':=hn 0
  have h1':=hn 1
  have h2':=hn 2
  omega

theorem exists_other (i:Fin 3) : ∃ j:Fin 3,i≠j := by
  by_cases hi:i=0
  · exact ⟨1,by rw [hi];decide⟩
  · exact ⟨0,hi⟩

theorem goodDim_of_bounds (O:DotIso (Site d)) (hproj:GoodProjection O)
    (hbal:GoodBalanced O) : GoodDim O := by
  constructor
  · intro m
    obtain ⟨i,hi⟩:=dominant_type m
    obtain ⟨j,hij⟩:=exists_other i
    have hdim:=exact_dimension O m i j hij
    have hr:=hproj i (changed m i)
    by_cases ht:(changed m i).card≤d
    · rw [min_eq_right ht] at hr
      omega
    · rw [min_eq_left (by omega)] at hr
      omega
  · intro m hf
    obtain ⟨i,hi⟩:=dominant_type m
    obtain ⟨j,hij⟩:=exists_other i
    have hdim:=exact_dimension O m i j hij
    have hr:=hproj i (changed m i)
    have hfar:=hf i
    unfold Near at hfar
    by_cases ht:(changed m i).card≤d
    · rw [min_eq_right ht] at hr
      omega
    · rw [min_eq_left (by omega)] at hr
      by_cases hb:1990*d≤1000*(changed m i).card
      · have hr':999*d≤1000*projRank O i (changed m i) := by omega
        have hn:=hbal m i j
        have hcr : 10*d<1000*compRank O i j (changed m i) (typeClass m j) := by
          by_contra hle
          exact hn ⟨hij,hi,hb,hr',by omega⟩
        omega
      · omega

theorem conditional_refutation (O:DotIso (Site d)) (hd:0<d)
    (hp:GoodProjection O) (hb:GoodBalanced O) :
    (∃ a b c,Covers O a b c) ∧ ∀ a b c,TwoBasis a b c→¬ Covers O a b c :=
  abstract_refutation O hd (goodDim_of_bounds O hp hb)

#print axioms conditional_refutation
end
end QuantumCover
