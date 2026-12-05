module
public import EH1962P1Forward
public import EH1962P1Area
public import EH1962P1Upper

@[expose] public section
noncomputable section
namespace ErdosHanani1962
open Filter
open scoped Classical Topology

/-- Every coefficient below two in the literal forward-neighborhood
condition (37) fails, even for a sequence whose every unsigned term
is at least one and whose unsigned sum diverges to infinity. The
entire set of finite Cesàro limits of signed partial sums is empty. -/
theorem erdos_hanani_1962_problem1_counterexample {C : ℝ} (hC : C<2) :
    ∃ a : ℕ→ℝ, (∀ n : ℕ, 1≤a n) ∧ Divergent a ∧
      ForwardMass C a ∧ attainable a = ∅ := by
  obtain ⟨p,hp⟩ := P1Param.exists_margin C hC
  refine ⟨p.seq,p.seq_ge_one,p.seq_divergent,p.seq_forward hp,?_⟩
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro L hL
  obtain ⟨ε,hε,hconv⟩ := hL
  exact p.seq_no_cesaro hε hconv

theorem sufficientConstant_mono {C C' : ℝ} (hCC' : C≤C')
    (hC : SufficientConstant C) : SufficientConstant C' := by
  intro a ha hd hf
  exact hC a ha hd (forwardMass_mono hCC' hf)

theorem sufficientConstant_positive {C : ℝ} (hC : SufficientConstant C) :
    PositiveSufficientConstant C := by
  intro a ha hd hf
  exact hC a (fun n hn => (ha n hn).le) hd hf

/-- Exact sharp resolution of the 1962 Problem 1 forward mass
coefficient, in the nonnegative divergent convention of the original
paper. The upper direction is Erdős–Hanani Theorem 2 (1962);
the lower direction rules out every smaller real coefficient. -/
theorem erdos_hanani_1962_problem1_sharp {C : ℝ} :
    SufficientConstant C ↔ 2≤C := by
  constructor
  · intro hs
    by_contra h
    obtain ⟨a,ha,hd,hf,hempty⟩ :=
      erdos_hanani_1962_problem1_counterexample (lt_of_not_ge h)
    have hall := hs a (fun n _ => le_trans (by norm_num) (ha n)) hd hf
    rw [hempty] at hall
    have hmem : (0:ℝ)∈(Set.univ:Set ℝ) := Set.mem_univ _
    rw [← hall] at hmem
    exact hmem
  · intro h
    exact sufficientConstant_mono h sufficient_two

/-- The same sharp coefficient in the strictly positive formulation,
so no interpretation of division by zero enters the negative answer. -/
theorem erdos_hanani_1962_problem1_sharp_positive {C : ℝ} :
    PositiveSufficientConstant C ↔ 2≤C := by
  constructor
  · intro hs
    by_contra h
    obtain ⟨a,ha,hd,hf,hempty⟩ :=
      erdos_hanani_1962_problem1_counterexample (lt_of_not_ge h)
    have hall := hs a (fun n _ => lt_of_lt_of_le (by norm_num) (ha n)) hd hf
    rw [hempty] at hall
    have hmem : (0:ℝ)∈(Set.univ:Set ℝ) := Set.mem_univ _
    rw [← hall] at hmem
    exact hmem
  · intro h
    exact sufficientConstant_positive (erdos_hanani_1962_problem1_sharp.mpr h)

/-- Literal two original suggestions, namely coefficient one and
coefficients arbitrarily close to one from above, are false. -/
theorem erdos_hanani_1962_problem1_negative_one :
    ¬PositiveSufficientConstant 1 := by
  intro h
  have h' := erdos_hanani_1962_problem1_sharp_positive.mp h
  norm_num at h'

theorem erdos_hanani_1962_problem1_negative_one_plus
    {η : ℝ} (hη : η<1) : ¬PositiveSufficientConstant (1+η) := by
  intro h
  have h' := erdos_hanani_1962_problem1_sharp_positive.mp h
  linarith

/-- The variable coefficient 1+η also fails in the small-tolerance
range tested by the original Theorem 2: a single witness works
simultaneously for every 0<η≤1/2. -/
theorem erdos_hanani_1962_problem1_negative_variable_small :
    ∃ a : ℕ→ℝ, (∀ n : ℕ, 1≤a n) ∧ Divergent a ∧ attainable a=∅ ∧
      ∀ η : ℝ, 0<η → η≤1/2 → ∀ᶠ n : ℕ in atTop,
        1≤n ∧ (1+η)*a n+η<forwardWindow a n η := by
  obtain ⟨a,ha,hd,hf,he⟩ :=
    erdos_hanani_1962_problem1_counterexample (C:=(3:ℝ)/2) (by norm_num)
  refine ⟨a,ha,hd,he,?_⟩
  intro η hη hη'
  have hC : 1+η≤(3:ℝ)/2 := by linarith
  filter_upwards [(forwardMass_mono hC hf) η hη] with n hn
  exact ⟨hn.1,hn.2 ((show (0:ℝ)<1 by norm_num).trans_le (ha n))⟩

#print axioms erdos_hanani_1962_problem1_counterexample
#print axioms erdos_hanani_1962_problem1_sharp
#print axioms erdos_hanani_1962_problem1_sharp_positive
#print axioms erdos_hanani_1962_problem1_negative_one
#print axioms erdos_hanani_1962_problem1_negative_one_plus
#print axioms erdos_hanani_1962_problem1_negative_variable_small

end ErdosHanani1962

