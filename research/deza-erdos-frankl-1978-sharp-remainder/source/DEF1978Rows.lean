module
public import DEF1978Patterns
public import Mathlib.Data.Fintype.Prod

@[expose] public section
namespace DezaErdosFrankl1978

/-- Eight named points plus m disjoint two-point regular blocks, a native
finite ground of cardinality 8+2m. -/
abbrev Ground (m : ℕ) := Fin 8 ⊕ (Fin m × Fin 2)

theorem ground_card (m : ℕ) : Fintype.card (Ground m)=8+2*m := by
  simp [Ground,Fintype.card_sum,Fintype.card_prod,Nat.mul_comm]

/-- Actual set determined by a special pattern and selected regular blocks. -/
def makeRow {m : ℕ} (i : Pattern) (T : Finset (Fin m)) : Finset (Ground m) :=
  (basePattern i).disjSum (T.product (Finset.univ : Finset (Fin 2)))

theorem makeRow_card {m : ℕ} (i : Pattern) (T : Finset (Fin m)) :
    (makeRow i T).card = 2+2*patternWeight i + 2*T.card := by
  simp only [makeRow,Finset.card_disjSum,basePattern_card,Finset.product_eq_sprod,Finset.card_product,
    Finset.card_univ,Fintype.card_fin]
  omega

/-- Each actual row recovers its pattern and the chosen regular blocks. -/
theorem makeRow_eq_data {m : ℕ} {i j : Pattern} {T U : Finset (Fin m)}
    (he : makeRow i T = makeRow j U) : i=j ∧ T=U := by
  have hp : basePattern i = basePattern j := by
    simpa only [makeRow,Finset.toLeft_disjSum] using congrArg Finset.toLeft he
  have ht : T.product (Finset.univ : Finset (Fin 2)) =
      U.product (Finset.univ : Finset (Fin 2)) := by
    simpa only [makeRow,Finset.toRight_disjSum] using congrArg Finset.toRight he
  refine ⟨basePattern_injective hp,?_⟩
  ext x
  have hmem : (x,(0:Fin 2)) ∈ T.product (Finset.univ : Finset (Fin 2)) ↔
      (x,(0:Fin 2)) ∈ U.product (Finset.univ : Finset (Fin 2)) := by rw [ht]
  simpa only [Finset.product_eq_sprod,Finset.mem_product,Finset.mem_univ,and_true] using hmem

theorem makeRow_injective {m : ℕ} (i : Pattern) :
    Function.Injective (makeRow (m:=m) i) :=
  fun _ _ h => (makeRow_eq_data h).2

/-- Exact actual overlap, not a proxy for intersection. -/
theorem makeRow_inter_card {m : ℕ} (i j : Pattern) (T U : Finset (Fin m)) :
    (makeRow i T ∩ makeRow j U).card =
      (basePattern i ∩ basePattern j).card + 2*(T∩U).card := by
  have he : makeRow i T ∩ makeRow j U =
      (basePattern i ∩ basePattern j).disjSum
        ((T∩U).product (Finset.univ : Finset (Fin 2))) := by
    ext x
    cases x <;> simp [makeRow,Finset.mem_product]
  rw [he,Finset.card_disjSum,Finset.product_eq_sprod,Finset.card_product,Finset.card_univ,Fintype.card_fin]
  omega

/-- The rows from a fixed pattern: only select the remaining r−weight
regular blocks when the weight is at most r. -/
def fiber (m r : ℕ) (i : Pattern) : Finset (Finset (Ground m)) :=
  if patternWeight i ≤ r then
    ((Finset.univ : Finset (Fin m)).powersetCard (r-patternWeight i)).image (makeRow i)
  else ∅

theorem mem_fiber {m r : ℕ} {i : Pattern} {A : Finset (Ground m)} :
    A ∈ fiber m r i ↔ ∃ T : Finset (Fin m),
      patternWeight i≤r ∧ T.card=r-patternWeight i ∧ makeRow i T=A := by
  by_cases h : patternWeight i≤r
  · simp [fiber,h,Finset.mem_powersetCard]
  · simp [fiber,h]

def family (m r : ℕ) : Finset (Finset (Ground m)) :=
  Finset.univ.biUnion (fiber m r)

theorem mem_family {m r : ℕ} {A : Finset (Ground m)} :
    A∈family m r ↔ ∃ i : Pattern, ∃ T : Finset (Fin m),
      patternWeight i≤r ∧ T.card=r-patternWeight i ∧ makeRow i T=A := by
  simp [family,mem_fiber]

theorem family_uniform (m r : ℕ) : Uniform (2*r+2) (family m r) := by
  intro A hA
  obtain ⟨i,T,hi,hT,rfl⟩ := mem_family.mp hA
  rw [makeRow_card,hT]
  omega

private theorem inter_card_lt_of_same {α : Type*} [DecidableEq α]
    {A B : Finset α} (hAB : A≠B) (hcard : A.card=B.card) :
    (A∩B).card<A.card := by
  by_contra! hc
  have h : A∩B=A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hc
  have hab : A⊆B := by rw [← h]; exact Finset.inter_subset_right
  exact hAB (Finset.eq_of_subset_of_card_le hab hcard.ge)

private theorem row_good_of_baseGood {m r : ℕ} {i j : Pattern}
    {T U : Finset (Fin m)} (h : baseGood i j)
    (hi : (makeRow i T).card=2*r+2) (hj : (makeRow j U).card=2*r+2)
    (hne : makeRow i T≠makeRow j U) :
    (makeRow i T ∩ makeRow j U).card ∈ allowedEven r := by
  have hlt := inter_card_lt_of_same hne (hi.trans hj.symm)
  rw [hi] at hlt
  rw [mem_allowedEven_iff,makeRow_inter_card]
  rw [makeRow_inter_card] at hlt
  rcases h with ⟨hlo,heven⟩
  omega

/-- All actual triples, for every ground size and every uniformity, satisfy
the historical local pair property; the finite base lemma is used only
to select the even intersection pair. -/
theorem family_tripleGood (m r : ℕ) : TripleGood (allowedEven r) (family m r) := by
  intro A hA B hB C hC hAB hAC hBC
  have ha := family_uniform m r A hA
  have hb := family_uniform m r B hB
  have hc := family_uniform m r C hC
  obtain ⟨i,T,_,_,rfl⟩ := mem_family.mp hA
  obtain ⟨j,U,_,_,rfl⟩ := mem_family.mp hB
  obtain ⟨l,V,_,_,rfl⟩ := mem_family.mp hC
  rcases baseGood_triple i j l with h | h | h
  · exact Or.inl (row_good_of_baseGood h ha hb hAB)
  · exact Or.inr (Or.inl (row_good_of_baseGood h ha hc hAC))
  · exact Or.inr (Or.inr (row_good_of_baseGood h hb hc hBC))

end DezaErdosFrankl1978
