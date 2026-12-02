module
public import RandicThreshold
@[expose] public section
namespace AkbariRandic
open Finset
noncomputable section
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (G:SimpleGraph V) [DecidableRel G.Adj]

def gapSeq (q T:ℝ) (i:ℕ) : Finset V :=
  gap G (q*T^(2*i+1)) (q*T^(2*i+3))

theorem gapSeq_disjoint (q T:ℝ) (hq:0<q) (hT:1≤T) {i j:ℕ} (hij:i≠j) :
    Disjoint (gapSeq G q T i) (gapSeq G q T j) := by
  wlog h:i<j
  · exact (this G q T hq hT hij.symm (lt_of_le_of_ne (le_of_not_gt h) hij.symm)).symm
  rw [Finset.disjoint_left]
  intro v hv hw
  have hi := (mem_gap G).mp hv
  have hj := (mem_gap G).mp hw
  have hpow : q*T^(2*i+3)≤q*T^(2*j+1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT (by omega)) hq.le
  linarith [hi.2,hj.1]

theorem gap_select (q T:ℝ) (N:ℕ) (hq:0<q) (hT:1≤T) (hN:0<N) :
    ∃ i<N, mass G (gapSeq G q T i)≤2*((edges G).card:ℝ)/N := by
  have hdis : ∀ i∈range N,∀ j∈range N,i≠j→Disjoint (gapSeq G q T i) (gapSeq G q T j) :=
    fun _ _ _ _ hij=>gapSeq_disjoint G q T hq hT hij
  have hsum : (∑ i∈range N,mass G (gapSeq G q T i))≤2*((edges G).card:ℝ) := by
    have h:=mass_le_total G ((range N).biUnion (gapSeq G q T))
    unfold mass at h ⊢
    rw [sum_biUnion hdis] at h
    exact h
  by_contra! h
  have hlt : (∑ i∈range N,(2*((edges G).card:ℝ)/N)) <
      ∑ i∈range N,mass G (gapSeq G q T i) := by
    apply sum_lt_sum
    · intro i hi
      exact (h i (mem_range.mp hi)).le
    · exact ⟨0,mem_range.mpr hN,h 0 hN⟩
  simp only [sum_const,nsmul_eq_mul,card_range] at hlt
  have hNr : 0<(N:ℝ) := by exact_mod_cast hN
  have hcancel : (N:ℝ)*(2*((edges G).card:ℝ)/N)=2*((edges G).card:ℝ) := by
    field_simp
  rw [hcancel] at hlt
  linarith

end
end AkbariRandic
