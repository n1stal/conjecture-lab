module
public import PhysicalInteger
public import NegativeAllIndices
public import NegativeShannonPhysical
public import NegativeExplicitFifth

/-! Full actual Pauli stabilizer-entropy ordering dichotomy, including
the Shannon extension and literal normalized bipartite wavefunctions. -/
@[expose] public section
noncomputable section
namespace E27
open scoped BigOperators Classical
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

/-- The actual physical stabilizer entropy for every positive order. At
one, the exact Shannon expression is used instead of division by zero. -/
def stabilizerEntropy {n}(f:H n→ℝ)(α:ℝ):ℝ:=
  if α=1 then stabilizerShannon f else stabilizerRenyi f α

/-- Universally sorted CB optimality among simultaneous Schmidt-label
permutations, for all genuine finite qubit systems and nonzero spectra. -/
def UniversalCBOrder (α:ℝ):Prop:=
  ∀(n:ℕ)(f:H n→ℝ), (∀x,0≤f x)→(∃x,f x≠0)→sortedCB f→
    ∀π:Equiv.Perm (H n), stabilizerEntropy f α≤stabilizerEntropy (f∘π) α

/-- Every excluded order has a true full-support Schmidt spectrum, not
only a signed Fourier counterexample. -/
theorem excluded_order_counterexample (α:ℝ)(hα:0<α)
    (he:¬∃m:ℕ,2≤m ∧ α=(m:ℝ)):
    ∃ n:ℕ,∃ f:H n→ℝ,∃π:Equiv.Perm (H n),
      (∀x,0<f x) ∧ sortedCB f ∧
      (∑x:H n×H n,‖correlated f x‖^2=1) ∧
      (∑x:H n×H n,‖correlated (f∘π) x‖^2=1) ∧
      (∀x:H n×H n,correlated (f∘π) x=correlated f (π x.1,π x.2)) ∧
      stabilizerEntropy (f∘π) α<stabilizerEntropy f α:=by
  by_cases h1:α=1
  · subst α
    obtain ⟨f,π,hf,hs,hN,hNp,hP,hlt⟩:=shannon_physical_counterexample
    exact ⟨6,f,π,hf,hs,hN,hNp,hP,by simpa[stabilizerEntropy] using hlt⟩
  · have hcounter:HasCounterexample α:=by
      rcases lt_or_gt_of_ne h1 with hlt|hgt
      · exact every_order_below_one_fails α hα hlt
      · apply every_noninteger_order_above_one_fails α hgt
        intro m hm
        have hm2:2≤m:=by
          by_contra hh
          have hm':(m:ℝ)≤1:=by exact_mod_cast (show m≤1 by omega)
          linarith
        exact he ⟨m,hm2,hm⟩
    obtain ⟨n,f,π,hf,hs,hlt⟩:=hcounter
    have hN:0<normSq f:=normSq_pos f ⟨0,(hf 0).ne'⟩
    have hNp:0<normSq (f∘π):=by rw[normSq_permute];exact hN
    exact ⟨n,f,π,hf,hs,correlated_norm_one _ hN,correlated_norm_one _ hNp,
      correlated_permute _ _,by simpa[stabilizerEntropy,h1] using hlt⟩

/-- Exact necessary and sufficient universal index set for computational
basis ordering under paired label permutations. This does not claim
unrestricted local-unitary optimality at the positive integer orders. -/
theorem actual_cb_order_iff (α:ℝ)(hα:0<α):
    UniversalCBOrder α ↔ ∃m:ℕ,2≤m ∧ α=(m:ℝ):=by
  constructor
  · intro h
    by_contra hn
    obtain ⟨n,f,π,hf,hs,_,_,_,hlt⟩:=excluded_order_counterexample α hα hn
    exact (not_lt_of_ge (h n f (fun x=>(hf x).le) ⟨0,(hf 0).ne'⟩ hs π)) hlt
  · rintro ⟨m,hm,rfl⟩ n f hf hn hs π
    have h1:(m:ℝ)≠1:=by exact_mod_cast (show m≠1 by omega)
    simpa[stabilizerEntropy,h1] using actual_integer_sorting f hf hn hs m hm π

#print axioms excluded_order_counterexample
#print axioms actual_cb_order_iff
end E27
end
