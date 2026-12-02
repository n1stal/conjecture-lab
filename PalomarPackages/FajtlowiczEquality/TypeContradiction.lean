module
public import TypeCounts
@[expose] public section
namespace Fajtlowicz
open scoped BigOperators
variable {I V:Type*} [Fintype I] [DecidableEq I] [DecidableEq V]
variable {X:I→I→Finset V} {T:I→V→Finset V} {C:I→Finset V}
    {anchor:I→V} {s w:ℕ}

/-- A uniform family of nonempty shared pair groups with their swap counts
and clique capacities cannot have three or more anchors. -/
theorem type_conditions_impossible (H:TypeConditions X T C anchor s w)
    (hI:3≤Fintype.card I) : False := by
  classical
  have hi0 : (Finset.univ:Finset I).Nonempty :=
    Finset.card_pos.mp (by simp; omega)
  obtain ⟨i,hi⟩ := hi0
  let J := Finset.univ.erase i
  let types : Finset (Finset V) := J.biUnion fun j=>(X i j).image (T i)
  have hm : ∀ A∈types, ∃ j∈J, ∃ a∈X i j,T i a=A := by
    intro A hA
    obtain ⟨j,hj,hA⟩ := Finset.mem_biUnion.mp hA
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hA
    exact ⟨j,hj,a,ha,he⟩
  have hfit : ∀ A∈types,A⊆(C i).erase (anchor i) := by
    intro A hA
    obtain ⟨j,hj,a,ha,rfl⟩ := hm A hA
    exact H.fits i j a ((Finset.mem_erase.mp hj).1.symm) ha
  have hdis : (types:Set (Finset V)).PairwiseDisjoint id := by
    intro A hA B hB hne
    obtain ⟨j,hj,a,ha,rfl⟩ := hm A hA
    obtain ⟨k,hk,b,hb,rfl⟩ := hm B hB
    exact types_disjoint H hI ((Finset.mem_erase.mp hj).1.symm)
      ((Finset.mem_erase.mp hk).1.symm) ha hb hne
  have hsumfit : ∑ A∈types,A.card ≤ ((C i).erase (anchor i)).card := by
    change (∑ A∈types,(id A).card) ≤ _
    rw [← Finset.card_biUnion hdis]
    exact Finset.card_le_card (by
      intro a ha
      obtain ⟨A,hA,ha⟩ := Finset.mem_biUnion.mp ha
      exact hfit A hA ha)
  have hgroup : ∀ j∈J, ∑ A∈types,typeCount X T i j A=(X i j).card := by
    intro j hj
    apply Eq.symm
    apply Finset.card_eq_sum_card_fiberwise
    intro a ha
    exact Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_image.mpr ⟨a,ha,rfl⟩⟩
  have htot : ∑ j∈J,(X i j).card ≤ ∑ A∈types,A.card := by
    calc
      ∑ j∈J,(X i j).card = ∑ j∈J,∑ A∈types,typeCount X T i j A := by
        apply Finset.sum_congr rfl
        intro j hj
        exact (hgroup j hj).symm
      _ = ∑ A∈types,∑ j∈J,typeCount X T i j A := Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum fun A _=>H.cap i A
  have hcard : J.card=Fintype.card I-1 := by
    exact Finset.card_erase_of_mem hi
  have htotals : ∑ j∈J,(X i j).card=J.card*s := by
    calc
      ∑ j∈J,(X i j).card = ∑ j∈J,s := Finset.sum_congr rfl
        (fun j hj=>H.size i j ((Finset.mem_erase.mp hj).1.symm))
      _ = _ := by simp
  have hcard2 : ((C i).erase (anchor i)).card=w-1 := by
    rw [Finset.card_erase_of_mem (H.anchor_mem i),H.private_size i]
  rw [htotals] at htot
  have hJ : 2≤J.card := by omega
  have hlow : 2*s≤J.card*s := Nat.mul_le_mul_right s hJ
  have hwP : 0<w := by
    have hp : 0<(C i).card := Finset.card_pos.mpr ⟨anchor i,H.anchor_mem i⟩
    rwa [H.private_size i] at hp
  have hl := H.lower
  omega

#print axioms type_conditions_impossible
end Fajtlowicz
