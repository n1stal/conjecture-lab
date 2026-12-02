module
public import SparsePaving
public import Relabel
public import PolynomialEvent
@[expose] public section
namespace GenusTutteStep
open Finset Matroid
set_option linter.unusedSectionVars false

def baseOne (p:Bool) (i:Fin 2) : Finset (Fin 8) :=
  if i=0 then {0,1,2,3} else if p then {3,4,5,6} else {4,5,6,7}

theorem baseOne_card : ∀p i,(baseOne p i).card=4 := by decide

theorem baseOne_inter : ∀p i j,i≠j→(baseOne p i∩baseOne p j).card=(if p then 1 else 0) := by decide

theorem baseOne_swap : (baseOne false 1).map (Equiv.swap (3:Fin 8) 7).toEmbedding=baseOne true 1 := by decide

noncomputable section
open Classical

def oneH (L:ℕ) (p:Bool) (i:Fin 2) : Finset (Fin 8×Fin L) := baseOne p i ×ˢ univ

theorem oneH_card (L:ℕ)(p:Bool)(i:Fin 2):(oneH L p i).card=4*L := by
  simp [oneH,card_product,baseOne_card]

theorem oneH_inter (L:ℕ)(p:Bool)(i j:Fin 2)(hne:i≠j):
    (oneH L p i∩oneH L p j).card=(if p then 1 else 0)*L := by
  simp [oneH,product_inter_product,card_product,baseOne_inter p i j hne]

theorem oneH_inj (L:ℕ)(hL:0<L)(p:Bool):Function.Injective (oneH L p) := by
  intro i j he
  by_contra hne
  have h:=oneH_inter L p i j hne
  rw [he,inter_self,oneH_card] at h
  cases p <;> simp at h <;> omega

theorem oneH_relabel (L:ℕ)(j:Fin 2) : ∃e: (Fin 8×Fin L)≃(Fin 8×Fin L),
    ∀i:Fin 2,i≠j→(oneH L false i).map e.toEmbedding=oneH L true i := by
  fin_cases j
  · refine ⟨Equiv.prodCongr (Equiv.swap (3:Fin 8) 7) (Equiv.refl (Fin L)),?_⟩
    intro i hi
    fin_cases i
    · exact False.elim (hi rfl)
    · change (baseOne false 1 ×ˢ (univ:Finset (Fin L))).map
           ((Equiv.swap (3:Fin 8) 7).toEmbedding.prodMap (Equiv.refl (Fin L)).toEmbedding)=
          baseOne true 1 ×ˢ univ
      rw [prodMap_map_product, baseOne_swap]
      simp
  · refine ⟨Equiv.refl _,?_⟩
    intro i hi
    fin_cases i
    · simp [oneH,baseOne]
    · exact False.elim (hi rfl)

theorem testOneCard : Fintype.card (Test 1)=1 := by decide

theorem one_assigned_eq (L:ℕ) (s:Test 1→ℕ)(J:Finset (Test 1))(f:J→Fin 2) :
    assignedCount (oneH L false) s J f=assignedCount (oneH L true) s J f := by
  have hn:¬Function.Surjective f:=by
    intro hs
    have h:=Fintype.card_le_of_surjective f hs
    simp only [Fintype.card_fin,Fintype.card_coe] at h
    have hJ:J.card≤Fintype.card (Test 1):=card_le_univ J
    rw [testOneCard] at hJ
    omega
  have hnot:∃ j:Fin 2,∀t:J,f t≠j:=by
    by_contra hh
    apply hn
    intro j
    by_contra hj
    exact hh ⟨j,fun t ht=>hj ⟨t,ht⟩⟩
  obtain ⟨j,hj⟩:=hnot
  obtain ⟨e,he⟩:=oneH_relabel L j
  exact assigned_relabel _ _ s J f e (fun t=>he (f t) (fun h=>hj t h))

def onlyPair : Pair 2 := ⟨(0,1),by decide⟩

def oneWitness (L:ℕ)(p:Test 2→ℕ×ℕ) : Prop :=
  (p (Sum.inl 0)=(4*L,4*L-1)) ∧ (p (Sum.inl 1)=(4*L,4*L-1)) ∧
  (p (Sum.inr (onlyPair,false))).1=L

theorem rank_mark_iff {E:Type*}[DecidableEq E]{h:ℕ}(M:Matroid E)(r:ℕ)(H:Fin h→Finset E)
    (hr : 0 < r)(hd:SparseRank M r H)(hc:∀i,(H i).card=r)(S:Finset E) :
    (S.card=r ∧ rankN M S=r-1)↔ ∃i,S=H i := by
  constructor
  · rintro ⟨hs,hR⟩
    by_contra h
    have h' :=hd S
    rw [ite_eq_right h,hs,min_self] at h'
    omega
  · rintro ⟨i,hi⟩
    have h' :=hd S
    rw [ite_eq_left (show ∃ i,S=H i from ⟨i,hi⟩)] at h'
    exact ⟨by rw [hi,hc],h'⟩

theorem one_witness_false_empty (L:ℕ)(hL:0<L)(M:Matroid (Fin 8×Fin L))
    (hd:SparseRank M (4*L) (oneH L false)) :
    IsEmpty {A:Tuple (Fin 8×Fin L) 2 // oneWitness L (genusProfile M A)} := by
  refine ⟨fun ⟨A,hA⟩=>?_⟩
  obtain ⟨h0,h1,hI⟩:=hA
  have h0': (A 0).card=4*L ∧ rankN M (A 0)=4*L-1:=by
    exact ⟨congrArg Prod.fst h0,congrArg Prod.snd h0⟩
  have h1': (A 1).card=4*L ∧ rankN M (A 1)=4*L-1:=by
    exact ⟨congrArg Prod.fst h1,congrArg Prod.snd h1⟩
  obtain ⟨i,hi⟩:=(rank_mark_iff M (4*L) (oneH L false) (by omega) hd (oneH_card L false) _).mp h0'
  obtain ⟨j,hj⟩:=(rank_mark_iff M (4*L) (oneH L false) (by omega) hd (oneH_card L false) _).mp h1'
  change (A 0∩A 1).card=L at hI
  rw [hi,hj] at hI
  by_cases h:i=j
  · subst j
    rw [inter_self,oneH_card] at hI
    omega
  · rw [oneH_inter _ _ _ _ h] at hI
    simp at hI
    omega

theorem one_witness_true_nonempty (L:ℕ)(hL:0<L)(M:Matroid (Fin 8×Fin L))
    (hd:SparseRank M (4*L) (oneH L true)) :
    Nonempty {A:Tuple (Fin 8×Fin L) 2 // oneWitness L (genusProfile M A)} := by
  refine ⟨⟨oneH L true,?_⟩⟩
  have h(i:Fin 2): (genusProfile M (oneH L true)) (Sum.inl i)=(4*L,4*L-1):=by
    obtain ⟨hC,hR⟩:=(rank_mark_iff M (4*L) (oneH L true) (by omega) hd (oneH_card L true) _).mpr ⟨i,rfl⟩
    exact Prod.ext hC hR
  refine ⟨h 0,h 1,?_⟩
  change (oneH L true 0∩oneH L true 1).card=L
  rw [oneH_inter _ _ _ _ (by decide)]
  simp

theorem genus_one_pair (L:ℕ)(hL:2≤L) :
    ∃M M':Matroid (Fin 8×Fin L), M.E=Set.univ ∧ M'.E=Set.univ ∧
      M.eRank.toNat=4*L ∧ M'.eRank.toNat=4*L ∧
      SparseRank M (4*L) (oneH L false) ∧ SparseRank M' (4*L) (oneH L true) ∧
      genusTutte M 1=genusTutte M' 1 ∧ genusTutte M 2≠genusTutte M' 2 := by
  have hN:4*L<Fintype.card (Fin 8×Fin L):=by simp; omega
  have hin(p:Bool)(i j:Fin 2)(hne:i≠j):(oneH L p i∩oneH L p j).card+2≤4*L:=by
    rw [oneH_inter L p i j hne]
    cases p <;> simp <;> omega
  obtain ⟨M,hE,hR,hd⟩:=sparse_paving_exists (4*L) (oneH L false) (by omega) hN (oneH_card L false) (hin false)
  obtain ⟨M',hE',hR',hd'⟩:=sparse_paving_exists (4*L) (oneH L true) (by omega) hN (oneH_card L true) (hin true)
  refine ⟨M,M',hE,hE',hR,hR',hd,hd',?_,?_⟩
  · apply genus_eq_of_profileCount M M' (4*L) hR hR'
    intro p
    apply profileCount_eq_of_events M M' (4*L) (oneH L false) (oneH L true) (by omega) hd hd'
       (oneH_card L false) (oneH_card L true)
    exact all_events_eq_of_assigned (oneH L false) (oneH L true) (by decide) (oneH_inj L (by omega) false)
       (oneH_inj L (by omega) true) (one_assigned_eq L)
  · intro he
    have hh:=genus_event_eq M M' (4*L) hR hR'
       (profile_valid M _ _ hd (oneH_card L false)) (profile_valid M' _ _ hd' (oneH_card L true))
       he (oneWitness L)
    have hEmpty:=one_witness_false_empty L (by omega) M hd
    have hNonempty:=one_witness_true_nonempty L (by omega) M' hd'
    have hn:0<Nat.card {A:Tuple (Fin 8×Fin L) 2 // oneWitness L (genusProfile M' A)}:=by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_pos_iff.mpr hNonempty
    have hz:Nat.card {A:Tuple (Fin 8×Fin L) 2 // oneWitness L (genusProfile M A)}=0:=by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_eq_zero_iff.mpr hEmpty
    omega

end
end GenusTutteStep
