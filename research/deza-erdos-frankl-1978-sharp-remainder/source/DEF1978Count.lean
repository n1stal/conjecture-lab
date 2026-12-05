module
public import DEF1978Rows
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section
namespace DezaErdosFrankl1978
open scoped BigOperators

/-- Binomial m choose (r-s), interpreted as zero when the lower index
would be negative. -/
def shiftedChoose (m r s : ℕ) : ℕ :=
  if s≤r then m.choose (r-s) else 0

@[simp] theorem shiftedChoose_zero (m r : ℕ) :
    shiftedChoose m r 0 = m.choose r := by simp [shiftedChoose]

theorem fiber_card (m r : ℕ) (i : Pattern) :
    (fiber m r i).card = shiftedChoose m r (patternWeight i) := by
  by_cases h : patternWeight i≤r
  · rw [fiber,ite_eq_left h,Finset.card_image_of_injective _ (makeRow_injective i),
      Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin,
      shiftedChoose,ite_eq_left h]
  · simp [fiber,shiftedChoose,h]

/-- Two different named base patterns give disjoint actual fibers. -/
theorem fiber_disjoint {m r : ℕ} {i j : Pattern} (hne : i≠j) :
    Disjoint (fiber m r i) (fiber m r j) := by
  apply Finset.disjoint_left.mpr
  intro A hi hj
  obtain ⟨T,_,_,hT⟩ := mem_fiber.mp hi
  obtain ⟨U,_,_,hU⟩ := mem_fiber.mp hj
  exact hne (makeRow_eq_data (hT.trans hU.symm)).1

/-- Exact cardinality from the 2+7+2+1 special patterns. All regular
block choices are actual finite subsets, and distinct fibers never overlap. -/
theorem family_card (m r : ℕ) :
    (family m r).card =
      2*m.choose r+7*shiftedChoose m r 1+2*shiftedChoose m r 2+
        shiftedChoose m r 3 := by
  unfold family
  rw [Finset.card_biUnion]
  · simp only [fiber_card,← Finset.univ_disjSum_univ,Finset.sum_disjSum,
      patternWeight,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      Nat.nsmul_eq_mul,shiftedChoose_zero]
    omega
  · intro i _ j _ hij
    exact fiber_disjoint hij

/-- Pascal's identity with safe negative-index convention. -/
theorem shiftedChoose_succ (m r s : ℕ) :
    shiftedChoose (m+1) r s =
      shiftedChoose m r s + shiftedChoose m r (s+1) := by
  by_cases hs : s≤r
  · by_cases hs' : s+1≤r
    · simp only [shiftedChoose,ite_eq_left hs,ite_eq_left hs']
      have he : r-s=(r-(s+1))+1 := by omega
      rw [he,Nat.choose_succ_succ]
      simp only [Nat.succ_eq_add_one]
      omega
    · have he : r=s := by omega
      subst r
      simp [shiftedChoose,hs']
  · have hs' : ¬s+1≤r := by omega
    simp [shiftedChoose,hs,hs']

theorem choose_add_three (m r : ℕ) :
    (m+3).choose r = m.choose r + 3*shiftedChoose m r 1 +
      3*shiftedChoose m r 2 + shiftedChoose m r 3 := by
  have h0 := shiftedChoose_succ m r 0
  have h1 := shiftedChoose_succ m r 1
  have h2 := shiftedChoose_succ m r 2
  have h3 := shiftedChoose_succ (m+1) r 0
  have h4 := shiftedChoose_succ (m+1) r 1
  have h5 := shiftedChoose_succ (m+2) r 0
  simp only [shiftedChoose_zero,Nat.add_assoc,Nat.reduceAdd] at h0 h1 h2 h3 h4 h5
  omega

/-- Exact count written without truncated subtraction: the conjectured
bound is 2*choose(m+3,r), the added exceptional contribution is the
first shifted choose, and all losses have smaller shifted degree. -/
theorem family_card_balance (m r : ℕ) :
    (family m r).card + 4*shiftedChoose m r 2 + shiftedChoose m r 3 =
      2*(m+3).choose r + shiftedChoose m r 1 := by
  rw [family_card,choose_add_three]
  omega

/-- Base case already gives a full eventual-conjecture counterexample. -/
theorem family_card_one (m : ℕ) : (family m 1).card=8+2*m-1 := by
  rw [family_card]
  simp [shiftedChoose]
  omega

end DezaErdosFrankl1978
