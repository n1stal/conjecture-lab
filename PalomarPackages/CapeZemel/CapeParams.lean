module
public import CapeReduced
public import CapePairLayer

@[expose] public section
namespace CapeZemel
noncomputable section
variable {n : ℕ}

def ValidParams (η : Fin n → ℕ) (k l : ℕ) : Prop :=
  ∃ r : ℕ, (doubles η).card+r=k ∧
    (doubles η).card+((singles η).card-r)=l ∧
    2*r≤(singles η).card

theorem validParams_swap (η : Fin n → ℕ) (k l : ℕ) (i j : Fin n) :
    ValidParams (η ∘ Equiv.swap i j) k l ↔ ValidParams η k l := by
  unfold ValidParams
  simp only [singles_swap,doubles_swap,Finset.card_map]

theorem validParams_of_matching {η : Fin n → ℕ} {k l : ℕ}
    {w : Equiv.Perm (Fin n)} {M : BracketMatching (singles η)}
    (hM : MatchAdmissible w (singles η) (doubles η) k l M) :
    ValidParams η k l := by
  have hsub : M.lefts ∪ M.rights ⊆ singles η := Finset.union_subset M.lefts_sub M.rights_sub
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint M.lefts_disjoint_rights,M.lefts_card,M.rights_card] at hc
  exact ⟨M.arcs.card,hM.1,hM.2.1,by omega⟩

theorem matchingCoeff_invalid (w : Equiv.Perm (Fin n)) (k l : ℕ)
    (η : Fin n → ℕ) (h : ¬ValidParams η k l) : matchingCoeff w k l η=0 := by
  unfold matchingCoeff matchingCount
  let : IsEmpty {M : BracketMatching (singles η) //
      MatchAdmissible w (singles η) (doubles η) k l M} :=
    ⟨fun M => h (validParams_of_matching M.property)⟩
  simp


theorem validParams_of_pair {η : Fin n → ℕ} {k l : ℕ}
    (hkl : k≤l) {P : Pair n} (hP : P∈fullPairs k l η) :
    ValidParams η k l := by
  simp only [fullPairs,Finset.mem_filter,Finset.mem_univ,true_and] at hP
  obtain ⟨⟨U,V,rfl,hU,hV⟩,hw⟩ := hP
  obtain ⟨hd,hk,hl,hr⟩ := pair_parameters hw hU hV
  exact ⟨k-(doubles η).card,hk,hl,by omega⟩

theorem allowedWeight_invalid (w : Equiv.Perm (Fin n)) (k l : ℕ)
    (η : Fin n → ℕ) (hkl : k≤l) (h : ¬ValidParams η k l) :
    (allowedWeight w k l η).card=0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro P _
  exact h (validParams_of_pair hkl P.property)

end
end CapeZemel
