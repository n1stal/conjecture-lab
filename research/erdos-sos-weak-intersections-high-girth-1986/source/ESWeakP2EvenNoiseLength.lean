module
public import ESWeakP2EvenNoisePair

@[expose] public section
namespace ErdosSos1986.P2
open Finset
open scoped Classical
variable {n : ℕ}
set_option maxHeartbeats 400000

@[irreducible] def lengthCycleEvent (G : SimpleGraph (Fin n)) (m : ℕ) (y : Bits n) : Prop :=
  ∃ c : (Fin m→Fin n) × (Fin m→Fin n), pairCycleEvent G c.1 c.2 y

theorem lengthCycle_prob {G : SimpleGraph (Fin n)} {D : ℕ}
    (hc : ∀u v : Fin n,u≠v → (codegPool G u v).card ≤ D)
    (p : Fin n→ℚ) (hp : ∀i,0≤p i ∧ p i≤1) {K : ℚ}
    (hK : (D:ℚ)*(∑x,(p x)^2)≤K) (m : ℕ) (hm : 2≤m) :
    probNoise p (lengthCycleEvent G m) ≤ K^m := by
  classical
  let Q (ab : (Fin m→Fin n) × (Fin m→Fin n)) := pairCycleEvent G ab.1 ab.2
  have he : ∀y : Bits n, lengthCycleEvent G m y ↔ ∃ab,Q ab y := by
    intro y
    unfold lengthCycleEvent
    rfl
  calc
    _ = probNoise p (fun y=>∃ab,Q ab y) := noiseEvent_congr p (lengthCycleEvent G m) _ he
    _ ≤ ∑ ab : (Fin m→Fin n) × (Fin m→Fin n), probNoise p (Q ab) :=
      noiseExists_univ (ι:=(Fin m→Fin n)×(Fin m→Fin n)) p hp Q
    _ = ∑ a : Fin m→Fin n, ∑ b : Fin m→Fin n, probNoise p (pairCycleEvent G a b) := by
      rw [Fintype.sum_prod_type]
    _ = ∑ a : Fin m→Fin n, ∑ b : Fin m→Fin n,
        if CycPair G a b then cycleWeight p a * cycleWeight p b else 0 := by
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      exact pairCycle_prob G p a b
    _ ≤ ((D:ℚ)*(∑x,(p x)^2))^m := even_cycle_weight_le hm hc p
    _ ≤ K^m := pow_le_pow_left₀ (by positivity) hK m

end ErdosSos1986.P2
