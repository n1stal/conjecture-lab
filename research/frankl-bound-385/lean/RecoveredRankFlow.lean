import RecoveredRankMonotonic
import RecoveredRankIntegral
open scoped BigOperators Interval
open Real Set MeasureTheory
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2000000
namespace FranklRecovery.Rank

theorem summation_parts (p w:ℕ→ℝ)(N:ℕ):
    (∑i∈Finset.range (N+1),p i*w i)=
      p N*(∑i∈Finset.range (N+1),w i)-
        ∑k∈Finset.range N,(p (k+1)-p k)*(∑i∈Finset.range (k+1),w i):=by
  induction N with
  | zero=>simp
  | succ N ih=>
    rw [show N+1+1=N+1+1 from rfl]
    calc
      _= (∑i∈Finset.range (N+1),p i*w i)+p (N+1)*w (N+1):=Finset.sum_range_succ _ _
      _=p N*(∑i∈Finset.range (N+1),w i)-
        (∑k∈Finset.range N,(p (k+1)-p k)*(∑i∈Finset.range (k+1),w i))+p (N+1)*w (N+1):=by rw [ih]
      _=_:=by
        rw [Finset.sum_range_succ w (N+1),Finset.sum_range_succ (fun k=>(p (k+1)-p k)*(∑i∈Finset.range (k+1),w i)) N]
        ring

def rankMix (n:ℕ)(p:Fin (n+1)→ℝ)(t:ℝ):ℝ:=∑i:Fin (n+1),mass n i.val t*p i

theorem surv_antitone (n k:ℕ):AntitoneOn (surv n k) (Icc (0:ℝ) 1):=by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (surv_continuous n k).continuousOn
  · intro x _
    exact (hasDerivAt_surv n k x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(hasDerivAt_surv n k x).deriv]
    exact neg_nonpos.mpr (dens_nonneg _ _ (interior_subset hx))

theorem rankMix_monotone (n:ℕ)(p:Fin (n+1)→ℝ)(hp:Monotone p):
    MonotoneOn (rankMix n p) (Icc (0:ℝ) 1):=by
  cases n with
  | zero=>
    intro a ha b hb hab
    simp [rankMix,mass_eq]
  | succ n=>
    let P (k:ℕ):ℝ:=if h:k<n+2 then p ⟨k,h⟩ else p (Fin.last (n+1))
    have inc (k:ℕ)(hk:k<n+1):0≤P (k+1)-P k:=by
      unfold P
      rw [dite_eq_left (by omega),dite_eq_left (by omega)]
      exact sub_nonneg.mpr (hp (by exact Nat.le_succ k))
    have expr (t:ℝ):rankMix (n+1) p t=P (n+1)-
        ∑k∈Finset.range (n+1),(P (k+1)-P k)*surv n k t:=by
      unfold rankMix
      have E:(∑i:Fin (n+2),mass (n+1) i.val t*p i)=
          ∑k∈Finset.range (n+2),P k*mass (n+1) k t:=by
        rw [←Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl
        intro i _
        simp [P]
        ring
      rw [E,summation_parts,mass_sum,mul_one]
      simp_rw [surv_eq]
    intro a ha b hb hab
    rw [expr a,expr b]
    apply sub_le_sub_left
    exact Finset.sum_le_sum (fun k hk=>mul_le_mul_of_nonneg_left
      (surv_antitone n k ha hb hab) (inc k (Finset.mem_range.mp hk)))

theorem rankMix_continuous (n:ℕ)(p:Fin (n+1)→ℝ):Continuous (rankMix n p):=by
  unfold rankMix
  exact continuous_finsetSum _ (fun i _=>(mass_continuous n i.val).mul continuous_const)

/-- A positive flow transferred from one time cell to its adjacent later
cell contributes nonpositively against a nondecreasing rank mixture.
Exactly the sign used by the frozen LP prices. -/
theorem adjacent_flow_nonpos (f:ℝ→ℝ)(hf:Continuous f)(hm:MonotoneOn f (Icc (0:ℝ) 1))
    {a b c price:ℝ}(a0:0≤a)(hab:a≤b)(hbc:b≤c)(c1:c≤1)(he:b-a=c-b)(hp:0≤price):
    price*((∫t in a..b,f t)-(∫t in b..c,f t))≤0:=by
  have bmem:b∈Icc (0:ℝ) 1:=⟨a0.trans hab,hbc.trans c1⟩
  have h1:(∫t in a..b,f t)≤(∫t in a..b,f b):=
    intervalIntegral.integral_mono_on hab (hf.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
      (fun t ht=>hm ⟨a0.trans ht.1,ht.2.trans bmem.2⟩ bmem ht.2)
  have h2:(∫t in b..c,f b)≤(∫t in b..c,f t):=
    intervalIntegral.integral_mono_on hbc (continuous_const.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
      (fun t ht=>hm bmem ⟨bmem.1.trans ht.1,ht.2.trans c1⟩ ht.1)
  rw [intervalIntegral.integral_const,smul_eq_mul] at h1 h2
  have h3: (∫t in a..b,f t)≤∫t in b..c,f t:=by rw [he] at h1; exact h1.trans h2
  exact mul_nonpos_of_nonneg_of_nonpos hp (sub_nonpos.mpr h3)

#print axioms rankMix_monotone
#print axioms adjacent_flow_nonpos
end FranklRecovery.Rank
