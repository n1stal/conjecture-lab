module
public import SSCycleGraphClass
public import SSCycleHost
public import SSCyclePacking
public import SSCycleCode
public import SSCycleRamsey
public import SSCycleGrowth

@[expose] public section
namespace SSGraphIntersections.UnionCounterexample
open Finset
open scoped Classical

noncomputable def chosenCycleA (q:ℕ) : Fin (cycleN q)→Finset (Fin (cycleSlots q)) :=
  Classical.choose (cycle_code q)

lemma chosenCycleA_four (q:ℕ) : FourSeparated (chosenCycleA q) :=
  Classical.choose_spec (cycle_code q)

lemma cycle_color_exists (q:ℕ) :
    ∃ col:Edge (cycleN q)→Bool,∀ b (C:Finset (Fin (cycleN q))),
      (∀i∈C,∀j∈C,i≠j→col (edge i j)=b)→C.card≤cycleSlots q := by
  apply cycle_ramsey (L:=cycleL q)
  · unfold cycleN
    apply Nat.pow_le_pow_right (by decide)
    omega
  · unfold cycleL
    positivity
  · rfl

noncomputable def chosenCycleCol (q:ℕ) : Edge (cycleN q)→Bool :=
  Classical.choose (cycle_color_exists q)

lemma chosenCycleCol_ramsey (q:ℕ) (b:Bool) (C:Finset (Fin (cycleN q))) :
    (∀i∈C,∀j∈C,i≠j→chosenCycleCol q (edge i j)=b)→C.card≤cycleSlots q :=
  Classical.choose_spec (cycle_color_exists q) b C

lemma chosen_cycle_poly (b:Bool) :
    PolynomialClass (evenCycleClass chosenCycleA chosenCycleCol b) := by
  refine ⟨8,6,?_⟩
  intro n F hF
  apply cycle_allowed_upper chosenCycleA chosenCycleA_four chosenCycleCol b
    (fun q C=>chosenCycleCol_ramsey q b C) F
  exact ⟨hF.1,fun G hG H hH hn=>(ofEvenCycleClass_iff (valid_inter (hF.1 G hG))).mp
    (hF.2 G hG H hH hn)⟩

noncomputable def cycleWitnessFamily (q:ℕ) : Finset (Graph (cycleHost q)) :=
  univ.image (fun i:Fin (cycleN q)=>cycleRow (chosenCycleA q i))

lemma cycleWitnessFamily_card (q:ℕ) : (cycleWitnessFamily q).card=cycleN q := by
  unfold cycleWitnessFamily
  have hinj : Function.Injective (fun i:Fin (cycleN q)=>cycleRow (chosenCycleA q i)) :=
    (cycleRow_injective q).comp (fourSeparated_injective (chosenCycleA_four q))
  rw [card_image_of_injective _ hinj]
  simp

lemma cycleWitnessFamily_ok (q:ℕ) :
    FamilyOK (OfGraphClass (evenCycleClass chosenCycleA chosenCycleCol false∪
      evenCycleClass chosenCycleA chosenCycleCol true)) (cycleWitnessFamily q) := by
  constructor
  · intro G hG
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hG
    exact cycleRow_valid _
  · intro G hG H hH hn
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hG
    obtain ⟨j,hj,rfl⟩:=mem_image.mp hH
    have hij:i≠j := by intro he; subst j; exact hn rfl
    rw [cycleRow_inter,ofClass_union]
    let U:=label (chosenCycleA q) i j
    change OfGraphClass (evenCycleClass chosenCycleA chosenCycleCol false) (cycleRow U) ∨
      OfGraphClass (evenCycleClass chosenCycleA chosenCycleCol true) (cycleRow U)
    rcases hcol : chosenCycleCol q (edge i j) with _|_
    · exact Or.inl ((ofEvenCycleClass_iff (cycleRow_valid U)).mpr ⟨q,i,j,hij,hcol,cycleRow_shape U⟩)
    · exact Or.inr ((ofEvenCycleClass_iff (cycleRow_valid U)).mpr ⟨q,i,j,hij,hcol,cycleRow_shape U⟩)

lemma even_cycle_union_not_polynomial :
    ¬PolynomialClass (evenCycleClass chosenCycleA chosenCycleCol false ∪
      evenCycleClass chosenCycleA chosenCycleCol true) := by
  rintro ⟨C,k,h⟩
  obtain ⟨q,hq⟩:=cycle_witness_grows C k
  have hh:=h (cycleHost q) (cycleWitnessFamily q) (cycleWitnessFamily_ok q)
  rw [cycleWitnessFamily_card] at hh
  exact (not_lt_of_ge hh) hq

/-- Strengthening of Simonovits–Sós's original §6 question:
the union property fails even for classes consisting solely of actual
vertex-disjoint unions of even cycles. The polynomial bounds apply to
arbitrary valid host-edge families, not just unions of cycles. -/
theorem polynomial_even_cycle_graph_classes_not_closed_under_union :
    ∃ L0 L1:Set GraphRepresentative,
      EvenCycleRepresentatives (L0∪L1) ∧
      PolynomialClass L0 ∧ PolynomialClass L1 ∧
      ¬PolynomialClass (L0∪L1) := by
  refine ⟨evenCycleClass chosenCycleA chosenCycleCol false,evenCycleClass chosenCycleA chosenCycleCol true,
    ?_,chosen_cycle_poly false,chosen_cycle_poly true,even_cycle_union_not_polynomial⟩
  intro P hP
  rcases hP with h|h
  · exact evenCycleClass_representatives _ _ false P h
  · exact evenCycleClass_representatives _ _ true P h

end SSGraphIntersections.UnionCounterexample
#print axioms SSGraphIntersections.UnionCounterexample.polynomial_even_cycle_graph_classes_not_closed_under_union
