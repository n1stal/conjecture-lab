module
public import ESWeakP2EvenNoiseLength

@[expose] public section
namespace ErdosSos1986.P2
open Finset
open scoped Classical
variable {n : ℕ}
set_option maxHeartbeats 400000

/-- Finite union bound starting from an arbitrary predicate rather than reducing
a potentially huge bounded existential into a Decidable instance. -/
theorem noiseEvent_le_union {ι : Type*} (p : Fin n→ℚ)
    (hp : ∀i,0≤p i ∧ p i≤1) (P : Bits n→Prop) [DecidablePred P]
    (T : Finset ι) (Q : ι→Bits n→Prop) [∀i,DecidablePred (Q i)]
    (h : ∀ y, P y → ∃i∈T,Q i y) :
    probNoise p P ≤ ∑i∈T,probNoise p (Q i) := by
  classical
  unfold probNoise
  rw [Finset.sum_comm]
  apply sum_le_sum
  intro y _
  have hn (j : ι) : 0≤(if Q j y then noiseMass p y else 0) := by
    split <;> first | exact noiseMass_nonneg hp y | exact le_rfl
  by_cases hy : P y
  · obtain ⟨j,hj,hQ⟩ := h y hy
    rw [if_pos hy]
    simpa only [if_pos hQ] using Finset.single_le_sum (fun k (_ : k∈T)=>hn k) hj
  · rw [if_neg hy]
    exact sum_nonneg (fun j _=>hn j)

end ErdosSos1986.P2
