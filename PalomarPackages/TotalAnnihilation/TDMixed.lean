module
public import TDMinThree

@[expose] public section
namespace TotalAnnihilation
open Finset
set_option linter.unusedSectionVars false
variable {V I : Type*} [DecidableEq V] [DecidableEq I]

def edgeCost (K:Finset V) : ℕ := if K.card=1 then 4 else if K.card=2 then 2 else 1
def weightSum (A:Finset I) (H:I→Finset V) : ℕ := ∑i∈A,edgeCost (H i)
def incCost (A:Finset I) (H:I→Finset V) (v:V) : ℕ := weightSum (inc A H v) H

def MixedCover (S:Finset V) (A:Finset I) (H:I→Finset V) : Prop :=
  ∃T:Finset V,T⊆S ∧ Hits A H T ∧ 6*T.card≤2*S.card+weightSum A H

theorem edgeCost_pos (K:Finset V) : 1≤edgeCost K := by unfold edgeCost; split_ifs <;> omega
theorem edgeCost_pair {K:Finset V} (h:K.card=2) : edgeCost K=2 := by simp [edgeCost,h]
theorem edgeCost_other {K:Finset V} (h:3≤K.card) : edgeCost K=1 := by simp [edgeCost,show K.card≠1 by omega,show K.card≠2 by omega]

theorem weightSum_card (A:Finset I) (H:I→Finset V) : A.card≤weightSum A H := by
  unfold weightSum
  calc
    A.card = ∑i∈A, (1:ℕ) := by simp
    _ ≤ _ := sum_le_sum fun i _ => edgeCost_pos (H i)

theorem weightSum_split {A J:Finset I} (H:I→Finset V) (h:J⊆A) :
    weightSum (A\J) H+weightSum J H=weightSum A H :=
  sum_sdiff h

theorem mixed_large_inc (S:Finset V) (A:Finset I) (H:I→Finset V)
    (hsub:∀i∈A,H i⊆S) (h2:∀i∈A,1≤(H i).card)
    (v:V) (hv:4≤incCost A H v)
    (hind:∀ B:Finset I,B.card<A.card→∀ (S':Finset V)(H':I→Finset V),
      (∀i∈B,H' i⊆S')→(∀i∈B,1≤(H' i).card)→MixedCover S' B H') :
    MixedCover S A H := by
  classical
  let J := inc A H v
  have hJ : J⊆A := filter_subset _ _
  have hJp : J.Nonempty := by
    by_contra! hn
    have he : J=∅ := hn
    have h : weightSum J H=0 := by simp [he,weightSum]
    have hh : 4≤weightSum J H := hv
    omega
  obtain ⟨i,hi⟩ := hJp
  have hvs := hsub i (mem_filter.mp hi).1 (mem_filter.mp hi).2
  have hless : (A\J).card<A.card := by
    have hc := card_sdiff_add_card_eq_card hJ
    have hp := card_pos.mpr (show J.Nonempty from ⟨i,hi⟩)
    omega
  have hremaining : ∀j∈A\J,H j⊆S.erase v := by
    intro j hj x hx
    have he := mem_sdiff.mp hj
    refine mem_erase.mpr ⟨?_,hsub j he.1 hx⟩
    intro eq
    subst x
    exact he.2 (mem_filter.mpr ⟨he.1,hx⟩)
  obtain ⟨T,hT,hhT,hcost⟩ := hind (A\J) hless (S.erase v) H hremaining
    (fun j hj=>h2 j (mem_sdiff.mp hj).1)
  refine ⟨insert v T,insert_subset hvs (hT.trans (erase_subset _ _)),?_,?_⟩
  · intro j hj
    by_cases hvj:j∈J
    · exact ⟨v,mem_insert_self _ _,(mem_filter.mp hvj).2⟩
    · obtain ⟨x,hx,hxj⟩ := hhT j (mem_sdiff.mpr ⟨hj,hvj⟩)
      exact ⟨x,mem_insert_of_mem hx,hxj⟩
  · have hc := card_insert_le v T
    have hs := card_erase_of_mem hvs
    have hSp : 0<S.card := card_pos.mpr ⟨v,hvs⟩
    have hW := weightSum_split H hJ
    have hh : 4≤weightSum J H := hv
    omega

theorem incCost_card_le (A:Finset I) (H:I→Finset V) (v:V) :
    (inc A H v).card ≤ incCost A H v := weightSum_card _ _

theorem sum_inc_card (S:Finset V) (A:Finset I) (H:I→Finset V)
    (hsub:∀i∈A,H i⊆S) : ∑v∈S,(inc A H v).card=∑i∈A,(H i).card := by
  classical
  calc
    _ = ∑v∈S,∑i∈A,if v∈H i then 1 else 0 := by
      apply sum_congr rfl
      intro v hv
      rw [inc,card_filter]
    _ = ∑i∈A,∑v∈S,if v∈H i then 1 else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      have he : S.filter (fun v => v∈H i)=H i := by
        ext v
        simp only [mem_filter,and_iff_right_iff_imp]
        exact fun h=>hsub i hi h
      rw [←card_filter,he]

theorem mixed_no_pairs (S:Finset V) (A:Finset I) (H:I→Finset V)
    (hsub:∀i∈A,H i⊆S) (h3:∀i∈A,3≤(H i).card)
    (hdeg:∀v,(inc A H v).card≤3) : MixedCover S A H := by
  classical
  have hmn : A.card≤S.card := by
    have h1 : 3*A.card≤∑i∈A,(H i).card := by
      simpa [Nat.mul_comm] using sum_le_sum (s:=A) (fun i hi => h3 i hi)
    have h2 : ∑v∈S,(inc A H v).card≤3*S.card := by
      simpa [Nat.mul_comm] using sum_le_sum (s:=S) (fun v _=>hdeg v)
    rw [sum_inc_card S A H hsub] at h2
    omega
  have hs (i:I) (hi:i∈A) : ∃K:Finset V,K⊆H i ∧ K.card=3 := exists_subset_card_eq (h3 i hi)
  choose K hK hk using hs
  let G : I→Finset V := fun i => if hi:i∈A then K i hi else ∅
  have hG (i:I) (hi:i∈A) : G i⊆H i := by simpa [G,hi] using hK i hi
  have hGc (i:I) (hi:i∈A) : (G i).card=3 := by simpa [G,hi] using hk i hi
  obtain ⟨T,hT,hh,hcard⟩ := triple_cover S A G (fun i hi=>(hG i hi).trans (hsub i hi)) hGc
  refine ⟨T,hT,?_,?_⟩
  · intro i hi
    obtain ⟨v,hv,hvi⟩ := hh i hi
    exact ⟨v,hv,hG i hi hvi⟩
  · have hw := weightSum_card A H
    omega

#print axioms mixed_large_inc
#print axioms mixed_no_pairs
end TotalAnnihilation
