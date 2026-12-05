module
public import ESWeakP2EvenNoiseBounded

@[expose] public section
namespace ErdosSos1986.P2
open Finset
open scoped Classical
variable {n : ℕ}
set_option maxHeartbeats 400000

/-- Probability of the presence of any simple even cycle under independent site retention. -/
theorem evenCycle_prob_le {G : SimpleGraph (Fin n)} {D : ℕ}
    (hc : ∀ u v : Fin n, u ≠ v → (codegPool G u v).card ≤ D) (p : Fin n→ℚ)
    (hp : ∀i,0≤p i ∧ p i≤1) {K : ℚ} (hK : (D:ℚ)*(∑x,(p x)^2)≤K)
    (hK0 : 0≤K) (hK1 : K<1) : probNoise p (EvenCycleIn G) ≤ K^2/(1-K) := by
  classical
  have he (y : Bits n) (hy : EvenCycleIn G y) : ∃m∈Ico 2 (n+1), lengthCycleEvent G m y := by
    obtain ⟨m,hm,a,b,hab,hs⟩:=evenCycleIn_bounded.mp hy
    refine ⟨m,hm,?_⟩
    unfold lengthCycleEvent pairCycleEvent
    exact ⟨(a,b),hab,hs⟩
  calc
    _ ≤ ∑m∈Ico 2 (n+1),probNoise p (lengthCycleEvent G m) :=
      noiseEvent_le_union p hp (EvenCycleIn G) (Ico 2 (n+1)) (lengthCycleEvent G) he
    _ ≤ ∑m∈Ico 2 (n+1),K^m := sum_le_sum (fun m h=>lengthCycle_prob hc p hp hK m (mem_Ico.mp h).1)
    _ ≤ K^2/(1-K) := cycleGeomBound hK0 hK1 _ _

/-- Literal sparse-product threshold used by the finite booster for four-cycle-free hosts. -/
theorem evenCycle_prob_one_lt {G : SimpleGraph (Fin n)}
    (hc : ∀u v : Fin n, u≠v → (codegPool G u v).card ≤ 1) (p : Fin n→ℚ)
    (hp : ∀i,0≤p i ∧ p i≤1) (hK : (∑x,(p x)^2)≤ 1/(10:ℚ)^14) :
    probNoise p (EvenCycleIn G) < 1/(10:ℚ)^21 := by
  apply lt_of_le_of_lt (evenCycle_prob_le (D:=1) hc p hp (K:=1/(10:ℚ)^14)
      (by simpa using hK) (by norm_num) (by norm_num))
  norm_num


end ErdosSos1986.P2
