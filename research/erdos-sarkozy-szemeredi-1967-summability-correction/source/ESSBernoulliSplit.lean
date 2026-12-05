module
public import ESSBernoulliTails

@[expose] public section
noncomputable section
namespace ESS1967
open BenkoskiErdos1974 Finset
open scoped BigOperators Classical

/-- Split literal finite product measure into two disjoint coordinate sets. -/
theorem sampleAvg_disjoint_product (P Q:Finset ℕ)(a:ℕ→ℝ)(hPQ:Disjoint P Q)
    (f:Finset ℕ→ℝ) :
    sampleAvg (P∪Q) a f =
      sampleAvg P a (fun S=>sampleAvg Q a (fun R=>f (S∪R))) := by
  classical
  induction P using Finset.induction_on generalizing f with
  | empty => simp [sampleAvg,sampleWeight]
  | insert p P hp ih =>
    have hpQ:p∉Q:=fun h=>Finset.disjoint_left.mp hPQ (mem_insert_self p P) h
    have hd:Disjoint P Q:=hPQ.mono_left (subset_insert p P)
    have hpU:p∉P∪Q:=by simp [hp,hpQ]
    rw [insert_union,sampleAvg_insert hpU,ih hd,sampleAvg_insert hp]
    apply sampleAvg_congr
    intro S hS
    rw [sampleAvg_add,sampleAvg_smul,sampleAvg_smul]
    simp only [insert_union]

theorem split_inter_left {P Q S R:Finset ℕ}
    (hd:Disjoint P Q)(hS:S⊆P)(hR:R⊆Q) : (S∪R)∩P=S := by
  ext v
  constructor
  · intro hv
    obtain ⟨hvU,hvP⟩:=mem_inter.mp hv
    rcases mem_union.mp hvU with h|h
    · exact h
    · exact (Finset.disjoint_left.mp hd hvP (hR h)).elim
  · intro hv
    exact mem_inter.mpr ⟨mem_union_left _ hv,hS hv⟩

theorem split_inter_right {P Q S R:Finset ℕ}
    (hd:Disjoint P Q)(hS:S⊆P)(hR:R⊆Q) : (S∪R)∩Q=R := by
  rw [union_comm]
  exact split_inter_left hd.symm hR hS

theorem sampleAvg_restrict {P L:Finset ℕ}(hL:L⊆P)(a:ℕ→ℝ)
    (f:Finset ℕ→ℝ) :
    sampleAvg P a (fun S=>f (S∩L))=sampleAvg L a f := by
  have hd:Disjoint L (P\L):=by
    rw [Finset.disjoint_left]
    intro v hvL hv
    exact (mem_sdiff.mp hv).2 hvL
  calc
    _=sampleAvg (L∪(P\L)) a (fun S=>f (S∩L)):=by rw [union_sdiff_of_subset hL]
    _=sampleAvg L a (fun S=>sampleAvg (P\L) a (fun R=>f ((S∪R)∩L))):=
      sampleAvg_disjoint_product _ _ a hd _
    _=sampleAvg L a f:=by
      apply sampleAvg_congr
      intro S hS
      calc
        _=sampleAvg (P\L) a (fun _=>f S):=by
          apply sampleAvg_congr
          intro R hR
          rw [split_inter_left hd hS hR]
        _=f S:=sampleAvg_const _ _ _

theorem eventProb_restrict {P L:Finset ℕ}(hL:L⊆P)(a:ℕ→ℝ)
    (E:Finset ℕ→Prop) :
    eventProb P a (fun S=>E (S∩L))=eventProb L a E :=
  sampleAvg_restrict hL a (fun S=>eventIndicator (E S))

/-- Independence of events on the two actual disjoint prime bands. -/
theorem eventProb_disjoint_and (P Q:Finset ℕ)(a:ℕ→ℝ)(hPQ:Disjoint P Q)
    (E F:Finset ℕ→Prop) :
    eventProb (P∪Q) a (fun S=>E (S∩P)∧F (S∩Q))=
      eventProb P a E*eventProb Q a F := by
  unfold eventProb
  rw [sampleAvg_disjoint_product P Q a hPQ]
  calc
    _=sampleAvg P a (fun S=>eventIndicator (E S)*
        sampleAvg Q a (fun R=>eventIndicator (F R))):=by
      apply sampleAvg_congr
      intro S hS
      calc
        _=sampleAvg Q a (fun R=>eventIndicator (E S)*eventIndicator (F R)):=by
          apply sampleAvg_congr
          intro R hR
          change eventIndicator (E ((S∪R)∩P) ∧ F ((S∪R)∩Q))=_
          rw [split_inter_left hPQ hS hR,split_inter_right hPQ hS hR]
          by_cases he:E S <;> by_cases hf:F R <;> simp [he,hf]
        _=_:=by rw [sampleAvg_smul]
    _=sampleAvg P a (fun S=>sampleAvg Q a (fun R=>eventIndicator (F R))*
        eventIndicator (E S)):=by
      apply sampleAvg_congr
      intro S _
      ring
    _=_:=by rw [sampleAvg_smul,mul_comm]

end ESS1967
