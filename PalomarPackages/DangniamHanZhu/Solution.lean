module
public import QuantumBalancedCount
public import QuantumBlockFibers
public import QuantumExistence
public import QuantumComplete

@[expose] public section
namespace QuantumCover
noncomputable section
set_option linter.unusedSectionVars false

theorem frame_bound (d:ℕ) : FrameFiberBound d := by
  intro i C a u v hu horth ha
  exact imageBlock_inverse_frame_fiber_le i C u hu horth v ha

/-- Dangniam–Han–Zhu Conjecture 1 is false for all sufficiently large
orders divisible by three: three unrestricted Pauli settings verify
the graph state, but no three settings using only two local axes per
site do. The bound on d is deliberately very conservative. -/
theorem counterexample_family (d:ℕ) (hd:24000000≤d) :
    ∃ G:SimpleGraph (Site d), (∃ a b c,graphCovers G a b c) ∧
      ∀ a b c,TwoBasis a b c→¬ graphCovers G a b c := by
  apply graph_from_event_bounds hd
  · intro i T
    apply projection_event_count i T
    intro C
    exact imageBlock_fiber_le i C
  · intro m i j
    exact balanced_event_count (by omega) m i j (frame_bound d)

theorem not_conjecture1 :
    ¬ ∀ (d:ℕ) (G:SimpleGraph (Site d)), (∃ a b c,graphCovers G a b c) →
      ∃ a b c,TwoBasis a b c ∧ graphCovers G a b c := by
  intro h
  obtain ⟨G,h1,h2⟩:=counterexample_family 24000000 (by omega)
  obtain ⟨a,b,c,ht,hc⟩:=h _ G h1
  exact h2 a b c ht hc

/-- Full source-fidelity version allowing incomplete local measurements.
The local cover number is exactly three, whereas its two-axis-restricted
variant is at least four. -/
theorem partial_counterexample_family (d:ℕ) (hd:24000000≤d) :
    ∃ G:SimpleGraph (Site d), (∃ a b c,PartialCovers G a b c) ∧
      (∀ a b,partialTest G a⊔partialTest G b≠⊤) ∧
      ∀ a b c,PartialTwoBasis a b c→¬PartialCovers G a b c := by
  apply partial_graph_from_event_bounds hd
  · intro i T
    apply projection_event_count i T
    intro C
    exact imageBlock_fiber_le i C
  · intro m i j
    exact balanced_event_count (by omega) m i j (frame_bound d)

theorem not_conjecture1_partial :
    ¬ ∀ (d:ℕ) (G:SimpleGraph (Site d)), (∃ a b c,PartialCovers G a b c) →
      ∃ a b c,PartialTwoBasis a b c ∧ PartialCovers G a b c := by
  intro h
  obtain ⟨G,h1,_,h2⟩:=partial_counterexample_family 24000000 (by omega)
  obtain ⟨a,b,c,ht,hc⟩:=h _ G h1
  exact h2 a b c ht hc

/-- Exact original numerical invariants, defined as minima over all finite
measurement families. This is the selected full refutation. -/
theorem numeric_counterexample_family (d:ℕ) (hd:24000000≤d) :
    ∃ G:SimpleGraph (Site d),localCoverNumber G=3 ∧ 4≤localTwoCoverNumber G := by
  apply numbers_from_event_bounds hd
  · intro i T
    apply projection_event_count i T
    intro C
    exact imageBlock_fiber_le i C
  · intro m i j
    exact balanced_event_count (by omega) m i j (frame_bound d)

theorem source_conjecture1_false :
    ¬ ∀ (d:ℕ) (G:SimpleGraph (Site d)), localCoverNumber G=localTwoCoverNumber G := by
  intro h
  obtain ⟨G,h1,h2⟩:=numeric_counterexample_family 24000000 (by omega)
  have he:=h 24000000 G
  omega

#print axioms numeric_counterexample_family
#print axioms source_conjecture1_false
#print axioms partial_counterexample_family
#print axioms not_conjecture1_partial
#print axioms counterexample_family
#print axioms not_conjecture1
end
end QuantumCover
