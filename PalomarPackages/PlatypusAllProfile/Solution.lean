module
public import SupportSimulation
@[expose] public section
open Matrix Finset Complex Filter
open scoped BigOperators Kronecker ComplexConjugate ComplexOrder MatrixOrder Topology
namespace PlatypusPPT
namespace General
noncomputable section
variable {m:ℕ}
/-- Exact assisted capacity of the physical general platypus channel,
including profiles with zero entries, together with uniqueness of the
water-filling root and a uniform strong converse. No unassisted claim. -/
theorem palomar_main_result (q:Coeff m) (hq:probability q):
    ∃c:RateRoot q,(∀d:RateRoot q,d.lam=c.lam)∧
      (∀R:ℝ,AchievableRate q R↔R≤c.rate)∧
      ∀η:ℝ,0<η→∃bound:ℕ→ℝ,Tendsto bound atTop (𝓝 0)∧
        ∀(N K:ℕ),0<K→∀p:Protocol m (finWire K) (finWire K) N,
          Real.exp ((N:ℝ)*(c.rate+η))≤(K:ℝ)→
          pairing (phi K) (run (actual q) p)≤bound N:=by
  obtain ⟨c,hR,hstrong⟩:=profile_capacity_strong q hq
  exact ⟨c,fun d=>rateRoot_unique_nonnegative q hq d c,hR,hstrong⟩
#print axioms palomar_main_result
end
end General
end PlatypusPPT
