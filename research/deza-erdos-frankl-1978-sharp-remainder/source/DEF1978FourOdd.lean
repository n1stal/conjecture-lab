module
public import DEF1978Base
public import Mathlib.Data.Fintype.Prod

@[expose] public section
namespace DezaErdosFrankl1978

abbrev OddGround (m : ℕ) := Fin 7 ⊕ (Fin m × Fin 2)
abbrev OddPattern := Fin 2 ⊕ Fin 6
abbrev OddIndex (m : ℕ) := (Fin 2 × Fin m) ⊕ Fin 6

theorem oddGround_card (m : ℕ) : Fintype.card (OddGround m) = 7 + 2*m := by
  simp [OddGround,Fintype.card_sum,Fintype.card_prod,Nat.mul_comm]

def oddPatternBase : OddPattern → Finset (Fin 7)
  | .inl p => if p=0 then {0,1} else {0,2}
  | .inr p => match p.val with
    | 0 => {0,1,3,5}
    | 1 => {0,1,4,6}
    | 2 => {0,2,3,6}
    | 3 => {0,2,4,5}
    | 4 => {0,1,2,3}
    | _ => {0,1,2,4}

def oddWeight : OddPattern → ℕ
  | .inl _ => 0
  | .inr _ => 1

def oddBaseGood (i j : OddPattern) : Prop :=
  (oddPatternBase i ∩ oddPatternBase j).card = 2

instance (i j : OddPattern) : Decidable (oddBaseGood i j) :=
  inferInstanceAs (Decidable ((oddPatternBase i ∩ oddPatternBase j).card = 2))

theorem oddPattern_card : ∀ p : OddPattern,
    (oddPatternBase p).card = 2 + 2*oddWeight p := by decide

theorem oddPattern_injective : Function.Injective oddPatternBase := by
  change ∀ i j : OddPattern, oddPatternBase i = oddPatternBase j → i=j
  decide

def oddTripleOK (i j k : OddPattern) : Prop :=
  (i=j → oddWeight i=0) → (i=k → oddWeight i=0) →
    (j=k → oddWeight j=0) →
    oddBaseGood i j ∨ oddBaseGood i k ∨ oddBaseGood j k

instance (i j k : OddPattern) : Decidable (oddTripleOK i j k) :=
  inferInstanceAs (Decidable ((i=j → oddWeight i=0) →
    (i=k → oddWeight i=0) → (j=k → oddWeight j=0) →
      oddBaseGood i j ∨ oddBaseGood i k ∨ oddBaseGood j k))

/-- Only the two small connecting-block patterns can recur in distinct rows. -/
theorem oddBaseGood_triple : ∀ i j k : OddPattern,
    (i=j → oddWeight i=0) → (i=k → oddWeight i=0) →
    (j=k → oddWeight j=0) →
    oddBaseGood i j ∨ oddBaseGood i k ∨ oddBaseGood j k := by
  change ∀ i j k : OddPattern, oddTripleOK i j k
  decide

theorem oddRegular_good_eq : ∀ i j : Fin 2,
    oddBaseGood (Sum.inl i) (Sum.inl j) → i=j := by decide

def oddCode {m : ℕ} : OddIndex m → OddPattern
  | .inl p => .inl p.1
  | .inr p => .inr p

def oddBlocks {m : ℕ} : OddIndex m → Finset (Fin m)
  | .inl p => {p.2}
  | .inr _ => ∅

/-- Actual odd-order rows in the named ground, not a cardinality surrogate. -/
def oddRow {m : ℕ} (i : OddIndex m) : Finset (OddGround m) :=
  (oddPatternBase (oddCode i)).disjSum
    ((oddBlocks i).product (Finset.univ : Finset (Fin 2)))

theorem oddRow_card {m : ℕ} (i : OddIndex m) : (oddRow i).card = 4 := by
  cases i with
  | inl p => simp [oddRow,oddCode,oddBlocks,oddPattern_card,oddWeight,
      Finset.card_disjSum,Fintype.card_fin]
  | inr p => simp [oddRow,oddCode,oddBlocks,oddPattern_card,oddWeight]

theorem oddRow_injective (m : ℕ) : Function.Injective (oddRow (m:=m)) := by
  intro i j he
  have hc : oddCode i = oddCode j := oddPattern_injective (by
    simpa only [oddRow,Finset.toLeft_disjSum] using congrArg Finset.toLeft he)
  have hb : oddBlocks i = oddBlocks j := by
    have ht : (oddBlocks i).product (Finset.univ : Finset (Fin 2)) =
        (oddBlocks j).product (Finset.univ : Finset (Fin 2)) := by
      simpa only [oddRow,Finset.toRight_disjSum] using congrArg Finset.toRight he
    ext x
    have hm : (x,(0:Fin 2)) ∈ (oddBlocks i).product (Finset.univ : Finset (Fin 2)) ↔
        (x,(0:Fin 2)) ∈ (oddBlocks j).product (Finset.univ : Finset (Fin 2)) := by rw [ht]
    simpa only [Finset.product_eq_sprod,Finset.mem_product,Finset.mem_univ,and_true] using hm
  cases i <;> cases j
  · simp [oddCode] at hc
    simp [oddBlocks] at hb
    exact congrArg Sum.inl (Prod.ext hc hb)
  · simp [oddCode] at hc
  · simp [oddCode] at hc
  · simpa [oddCode] using hc

theorem oddRow_inter_card {m : ℕ} (i j : OddIndex m) :
    (oddRow i ∩ oddRow j).card =
      (oddPatternBase (oddCode i) ∩ oddPatternBase (oddCode j)).card +
       2 * (oddBlocks i ∩ oddBlocks j).card := by
  have he : oddRow i ∩ oddRow j =
      (oddPatternBase (oddCode i) ∩ oddPatternBase (oddCode j)).disjSum
       ((oddBlocks i ∩ oddBlocks j).product (Finset.univ : Finset (Fin 2))) := by
    ext x
    cases x <;> simp [oddRow,Finset.mem_product]
  rw [he,Finset.card_disjSum,Finset.product_eq_sprod,Finset.card_product,Finset.card_univ,Fintype.card_fin]
  omega

theorem oddWeight_eq_zero_of_code_eq {m : ℕ} {i j : OddIndex m}
    (hne : i ≠ j) (hc : oddCode i = oddCode j) : oddWeight (oddCode i) = 0 := by
  cases i <;> cases j
  · rfl
  · simp [oddCode] at hc
  · simp [oddCode] at hc
  · exfalso
    apply hne
    simpa [oddCode] using hc

theorem oddGood_of_base {m : ℕ} {i j : OddIndex m}
    (hne : i ≠ j) (hg : oddBaseGood (oddCode i) (oddCode j)) :
    (oddRow i ∩ oddRow j).card = 2 := by
  have hblock : oddBlocks i ∩ oddBlocks j = ∅ := by
    cases i with
    | inr p => simp [oddBlocks]
    | inl p =>
      cases j with
      | inr q => simp [oddBlocks]
      | inl q =>
        have hpq : p.1=q.1 := oddRegular_good_eq p.1 q.1 hg
        have hneq : p.2 ≠ q.2 := by
          intro he
          exact hne (congrArg Sum.inl (Prod.ext hpq he))
        simp [oddBlocks,hneq]
  rw [oddRow_inter_card,hblock,Finset.card_empty]
  exact (show (oddPatternBase (oddCode i) ∩ oddPatternBase (oddCode j)).card = 2 from hg)

def oddFamily (m : ℕ) : Finset (Finset (OddGround m)) :=
  Finset.univ.image (oddRow (m:=m))

theorem oddFamily_uniform (m : ℕ) : Uniform 4 (oddFamily m) := by
  intro A hA
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hA
  exact oddRow_card i

theorem oddFamily_triple (m : ℕ) : TripleGood ({2} : Finset ℕ) (oddFamily m) := by
  intro A hA B hB C hC hAB hAC hBC
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hB
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hC
  have hij : i ≠ j := fun h => hAB (congrArg oddRow h)
  have hik : i ≠ k := fun h => hAC (congrArg oddRow h)
  have hjk : j ≠ k := fun h => hBC (congrArg oddRow h)
  rcases oddBaseGood_triple (oddCode i) (oddCode j) (oddCode k)
    (oddWeight_eq_zero_of_code_eq hij) (oddWeight_eq_zero_of_code_eq hik)
    (oddWeight_eq_zero_of_code_eq hjk) with h | h | h
  · exact Or.inl (Finset.mem_singleton.mpr (oddGood_of_base hij h))
  · exact Or.inr (Or.inl (Finset.mem_singleton.mpr (oddGood_of_base hik h)))
  · exact Or.inr (Or.inr (Finset.mem_singleton.mpr (oddGood_of_base hjk h)))

theorem oddFamily_card (m : ℕ) : (oddFamily m).card = 7+2*m-1 := by
  rw [oddFamily,Finset.card_image_of_injective _ (oddRow_injective m),Finset.card_univ]
  simp [OddIndex,Fintype.card_sum,Fintype.card_prod]; omega

#print axioms oddFamily_uniform
#print axioms oddFamily_triple
#print axioms oddFamily_card

end DezaErdosFrankl1978
