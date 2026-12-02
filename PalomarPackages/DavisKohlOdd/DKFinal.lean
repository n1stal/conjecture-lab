module
public import DKGeometry
@[expose] public section
namespace DK
open Finset BigOperators PowerSeries
def StableLattice (N t:ℕ) := {x:Fin N→ℕ // stableFeasible (t:ℝ) (natLift x)}
noncomputable def stableLatticeCount (N t:ℕ) := Nat.card (StableLattice N t)
noncomputable def stableHStar (N:ℕ) : PowerSeries ℤ :=
  (PowerSeries.mk fun t=>(stableLatticeCount N t:ℤ))*(1-X)^(N+1)
lemma stableLatticeCount_eq {N:ℕ} (hN:4≤N) (t:ℕ) : stableLatticeCount N t=latticeCount N t :=
  Nat.card_congr (Equiv.subtypeEquivRight fun x=>stableFeasible_iff hN (t:ℝ) (natLift x))
theorem davis_kohl_odd_source {n:ℕ} (hN:4≤n+1) (hn:Even n) :
    stableHStar (n+1)=pSeries (n+1)+X^(n/2+1) := by
  have he:stableHStar (n+1)=hStar (n+1):=by
    unfold stableHStar hStar ehrhartSeries
    congr 1
    ext t
    simp [stableLatticeCount_eq hN]
  rw [he,davis_kohl_odd hn]
#print axioms davis_kohl_odd_source
end DK
