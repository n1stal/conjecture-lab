module
public import SSOscRelabel
public import SSOscPeak
public import SSOscAnalysis
@[expose] public section
namespace SSGraphIntersections
open Filter
open scoped Topology

theorem osc_arbitrarily_large (N:ℕ) : ∃ n≥N, 0<n ∧ n^6≤24^6*oscMax oscLevels n :=by
  let b:=oscSeq N
  have hb : N+3 ≤ b :=oscSeq_large N
  obtain ⟨F,hF,hcard⟩:=osc_peak_family b (by omega)
  have ok : FamilyOK (OscTarget oscLevels) F :=by
    refine ⟨hF.1,?_⟩
    intro G hG H hH hh
    exact ⟨12*b,⟨N,rfl⟩,hF.2 G hG H hH hh⟩
  refine ⟨24*b,by omega,by omega,?_⟩
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ (hcard.trans (le_oscMax ok))

/-- Negative resolution of Simonovits--T. Sos Problem 7.4 (1980). The
isolate-insensitive target consists of actual whole edge intersections at
one fixed infinite set of marker sizes; there is no ambient-size parameter
in that set. The largest admissible family is uniformly polynomial, attains
positive order-six normalized peaks, and has arbitrarily small troughs. -/
theorem polynomial_intersections_without_power_asymptotic :
    ∃ L : Set ℕ, (∀ {n m:ℕ} (g:Vtx n ↪ Vtx m) {G:Graph n}, Valid G →
        (OscTarget L (oscMap g G) ↔ OscTarget L G)) ∧
      (∀ n,oscMax L n≤3*(n+1)^6) ∧
      (∀ N:ℕ,∃ n≥N,0<n ∧ n^6≤24^6*oscMax L n) ∧
      (∀ Q N:ℕ,∃ n≥N,0<n ∧ Q*oscMax L n≤n^6) ∧
      ∀ r c : ℝ,0<c → ¬ Tendsto (fun n:ℕ=>(oscMax L n:ℝ)/(n:ℝ)^r) atTop (𝓝 c) :=by
  refine ⟨oscLevels,(by intro n m g G hv; exact osc_target_isomorphic oscLevels g hv),fun n=> oscMax_le (fun F hF=>osc_global_bound oscLevels F hF),
    osc_arbitrarily_large,osc_arbitrarily_small,?_⟩
  exact no_real_power_law _ _ (by decide : 0<(24:ℕ)^6) osc_arbitrarily_large osc_arbitrarily_small
end SSGraphIntersections
#print axioms SSGraphIntersections.polynomial_intersections_without_power_asymptotic



