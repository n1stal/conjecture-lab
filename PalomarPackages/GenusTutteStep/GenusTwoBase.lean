module
public import BigDistinction
@[expose] public section
namespace GenusTutteStep
open Classical Finset Matroid
noncomputable section
set_option linter.unusedSectionVars false

variable {E:Type*} [Fintype E] [DecidableEq E]

def unionTest {k:ℕ} (i j:Fin k) (h:i<j) : Test k := Sum.inr (⟨(i,j),h⟩,true)

def twoWitness (L:ℕ) (s:Test 3→ℕ×ℕ) : Prop :=
  (∀i:Fin 3,s (Sum.inl i)=(3*L,2*L)) ∧
  (∀ (i j:Fin 3)(h:i<j),s (interTest i j h)=(2*L,2*L-1)) ∧
  (∀ (i j:Fin 3)(h:i<j),s (unionTest i j h)=(4*L,2*L))

theorem two_rank_mark_iff {h:ℕ}(M:Matroid E)(r:ℕ)(H:Fin h→Finset E)
    (hr:0 < r)(hd:SparseRank M r H)(hc:∀i,(H i).card=r)(S:Finset E):
    (S.card=r∧rankN M S=r-1) ↔ ∃i,S=H i := by
  rw [hd]
  constructor
  · rintro ⟨hC,hR⟩
    by_contra hn
    rw [ite_eq_right hn,hC,min_self] at hR
    omega
  · rintro ⟨i,hi⟩
    rw [ite_eq_left ⟨i,hi⟩,hi,hc]
    exact ⟨rfl,rfl⟩

theorem triple_card {A:Tuple E 3} {L:ℕ}
    (hN:Fintype.card E=4*L)
    (hC:∀i,(A i).card=3*L)
    (hU:∀i j,i<j→(A i∪A j).card=4*L) :
    ((A 0∩A 1)∩A 2).card=L := by
  let D:Fin 3→Finset E:=fun i=>univ \ A i
  have hc(i:Fin 3):(D i).card=L:=by
    change (univ \ A i).card=L
    rw [card_sdiff_of_subset (subset_univ _),card_univ,hN,hC]
    omega
  have hd(i j:Fin 3)(hij:i<j):Disjoint (D i) (D j):=by
    have he:A i∪A j=univ:=by
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_univ,hN,hU i j hij]
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hx':x∉A i:=(mem_sdiff.mp hx).2
    have hy':x∉A j:=(mem_sdiff.mp hy).2
    have hmem:x∈A i∪A j:=by rw [he]; exact mem_univ x
    exact (mem_union.mp hmem).elim hx' hy'
  have hd01:=hd 0 1 (by decide)
  have hd02:=hd 0 2 (by decide)
  have hd12:=hd 1 2 (by decide)
  have hdisj:Disjoint (D 0∪D 1) (D 2):=Finset.disjoint_union_left.mpr ⟨hd02,hd12⟩
  have hcard:(D 0∪D 1∪D 2).card=3*L:=by
    rw [card_union_of_disjoint hdisj,card_union_of_disjoint hd01,hc,hc,hc]
    omega
  have hEq:univ \ (D 0∪D 1∪D 2) = (A 0∩A 1)∩A 2:=by
    ext x
    simp [D]
  rw [←hEq,card_sdiff_of_subset (subset_univ _),card_univ,hN,hcard]
  omega

theorem two_witness_empty (L:ℕ)(hL:0 < L)(M:Matroid E)(H:Fin 3→Finset E)
    (hN:Fintype.card E=4*L)(hc:∀i,(H i).card=2*L)
    (hd:SparseRank M (2*L) H)(hmeet:∀x:E,¬∀i:Fin 3,x∈H i) :
    IsEmpty {A:Tuple E 3 // twoWitness L (genusProfile M A)} := by
  refine ⟨fun ⟨A,ha⟩=>?_⟩
  obtain ⟨hA,hI,hU⟩:=ha
  have hC(i:Fin 3):(A i).card=3*L:=congrArg Prod.fst (hA i)
  have hU'(i j:Fin 3)(hij:i<j):(A i∪A j).card=4*L:=congrArg Prod.fst (hU i j hij)
  have htr:=triple_card hN hC hU'
  have hm(i j:Fin 3)(hij:i<j):∃t:Fin 3,A i∩A j=H t:=by
    apply (two_rank_mark_iff M (2*L) H (by omega) hd hc _).mp
    exact ⟨congrArg Prod.fst (hI i j hij),congrArg Prod.snd (hI i j hij)⟩
  obtain ⟨x,hx⟩:=hm 0 1 (by decide)
  obtain ⟨y,hy⟩:=hm 0 2 (by decide)
  obtain ⟨z,hz⟩:=hm 1 2 (by decide)
  have hxy:x≠y:=by
    intro h
    have hh:A 0∩A 1=A 0∩A 2:=by rw [hx,hy,h]
    have he:(A 0∩A 1)∩A 2=A 0∩A 1:=by
      apply inter_eq_left.mpr
      rw [hh]
      exact inter_subset_right
    rw [he,hx,hc] at htr
    omega
  have hxz:x≠z:=by
    intro h
    have hh:A 0∩A 1=A 1∩A 2:=by rw [hx,hz,h]
    have he:(A 0∩A 1)∩A 2=A 0∩A 1:=by
      apply inter_eq_left.mpr
      rw [hh]
      exact inter_subset_right
    rw [he,hx,hc] at htr
    omega
  have hyz:y≠z:=by
    intro h
    have hh:A 0∩A 2=A 1∩A 2:=by rw [hy,hz,h]
    have hsub:A 0∩A 2⊆A 1:=by rw [hh]; exact inter_subset_left
    have he:(A 0∩A 1)∩A 2=A 0∩A 2:=by
      apply subset_antisymm
      · exact subset_inter (inter_subset_left.trans inter_subset_left) inter_subset_right
      · exact subset_inter (subset_inter inter_subset_left hsub) inter_subset_right
    rw [he,hy,hc] at htr
    omega
  have hall(i:Fin 3):i=x∨i=y∨i=z:=by
    fin_cases i <;> fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all
  have hn:((A 0∩A 1)∩A 2).Nonempty:=card_pos.mp (by omega)
  obtain ⟨e,he⟩:=hn
  have he0:e∈A 0:=(mem_inter.mp (mem_inter.mp he).1).1
  have he1:e∈A 1:=(mem_inter.mp (mem_inter.mp he).1).2
  have he2:e∈A 2:=(mem_inter.mp he).2
  apply hmeet e
  intro i
  rcases hall i with rfl|rfl|rfl
  · rw [←hx]; exact mem_inter.mpr ⟨he0,he1⟩
  · rw [←hy]; exact mem_inter.mpr ⟨he0,he2⟩
  · rw [←hz]; exact mem_inter.mpr ⟨he1,he2⟩

theorem two_witness_nonempty (L:ℕ)(hL:0 < L)(M:Matroid E)(H:Fin 3→Finset E)
    (hN:Fintype.card E=4*L)(hc:∀i,(H i).card=2*L)
    (hd:SparseRank M (2*L) H)
    (A:Tuple E 3)(hC:∀i,(A i).card=3*L)
    (hI:∀i j,i<j→∃t,A i∩A j=H t)(hU:∀i j,i<j→A i∪A j=univ) :
    Nonempty {A:Tuple E 3 // twoWitness L (genusProfile M A)} := by
  refine ⟨⟨A,?_,?_,?_⟩⟩
  · intro i
    change ((A i).card,rankN M (A i))=(3*L,2*L)
    have hn:¬∃t,A i=H t:=by
      rintro ⟨t,ht⟩
      have hh:=congrArg card ht
      rw [hC,hc] at hh
      omega
    have hr:=hd (A i)
    rw [ite_eq_right hn,hC,min_eq_left (by omega)] at hr
    exact Prod.ext (hC i) hr
  · intro i j hij
    change ((A i∩A j).card,rankN M (A i∩A j))=(2*L,2*L-1)
    obtain ⟨t,ht⟩:=hI i j hij
    obtain ⟨ha,hb⟩:=(two_rank_mark_iff M (2*L) H (by omega) hd hc _).mpr ⟨t,ht⟩
    exact Prod.ext ha hb
  · intro i j hij
    change ((A i∪A j).card,rankN M (A i∪A j))=(4*L,2*L)
    rw [hU i j hij]
    have hn:¬∃t,(univ:Finset E)=H t:=by
      rintro ⟨t,ht⟩
      have hh:=congrArg card ht
      rw [card_univ,hN,hc] at hh
      omega
    have hr:=hd univ
    rw [ite_eq_right hn,card_univ,hN,min_eq_left (by omega)] at hr
    exact Prod.ext (card_univ.trans hN) hr

#print axioms two_witness_empty
#print axioms two_witness_nonempty
end
end GenusTutteStep
