module
public import ESWeakP2EvenNoiseAux

@[expose] public section
namespace ErdosSos1986.P2
open Finset
open scoped Classical
variable {n : ℕ}
set_option maxHeartbeats 400000

@[irreducible] def pairCycleEvent (G : SimpleGraph (Fin n)) {m : ℕ}
    (a b : Fin m→Fin n) (y : Bits n) : Prop :=
  CycPair G a b ∧ ∀ i∈cycSites a b, y i=1

theorem pairCycle_prob (G : SimpleGraph (Fin n)) {m : ℕ} (p : Fin n→ℚ)
    (a b : Fin m→Fin n) :
    probNoise p (pairCycleEvent G a b) =
      if CycPair G a b then cycleWeight p a * cycleWeight p b else 0 := by
  classical
  by_cases hab : CycPair G a b
  · calc
      _ = probNoise p (fun y=>∀i∈cycSites a b,y i=1) :=
        noiseEvent_congr p (pairCycleEvent G a b) (fun y=>∀i∈cycSites a b,y i=1)
          (fun y=>by unfold pairCycleEvent; exact ⟨fun hy=>hy.2,fun hy=>⟨hab,hy⟩⟩)
      _ = _ := by rw [probNoise_all_ones,cycSites_prod hab,if_pos hab]
  · rw [if_neg hab]
    unfold probNoise
    apply sum_eq_zero
    intro y _
    exact if_neg (fun hy => hab ((show CycPair G a b ∧ ∀i∈cycSites a b,y i=1 from by
      unfold pairCycleEvent at hy; exact hy).1))

end ErdosSos1986.P2
