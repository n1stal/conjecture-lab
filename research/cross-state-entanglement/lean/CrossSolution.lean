module
public import CrossCostAchieve
import Mathlib.Tactic.FieldSimp
@[expose] public section
open Matrix Finset Complex Filter
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder Topology
namespace PlatypusPPT
namespace General
namespace Cross
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option maxRecDepth 4000
set_option maxHeartbeats 2400000
variable {m:ℕ}{w:Weights m}

namespace Root
variable (c:Root w)

theorem zero_if_inactive (i:Fin m)(hi:¬w.active i):c.s i=0:=by
  have hp:¬0<c.s i:=fun h=>hi ((c.s_pos_iff i).1 h)
  exact le_antisymm (le_of_not_gt hp) (c.nonneg i)

theorem costTerm_zero_if_inactive (i:Fin m)(hi:¬w.active i):
    chooseExp (w.alpha i+w.beta i) (w.beta i)=0:=by
  by_cases ha:w.alpha i=0
  · rw[ha,zero_add,chooseExp_self]
  · have hb:w.beta i=0:=by
      by_contra! h
      exact hi ⟨lt_of_le_of_ne (w.alpha_nonneg i) (Ne.symm ha),
        lt_of_le_of_ne (w.beta_nonneg i) (Ne.symm h)⟩
    rw[hb,chooseExp_zero]

theorem only_active_pureOpt (i:Fin m)(hi:w.active i)
    (h:∀j:Fin m,j≠i→¬w.active j):c.s i=c.pureOpt i:=by
  have hs:c.S=c.s i:=by
    rw[←c.sum_s]
    apply Finset.sum_eq_single i
    · intro j _ hj;exact c.zero_if_inactive j (h j hj)
    · simp
  have he:=c.balance i
  rw[hs] at he
  unfold pureOpt
  apply (eq_div_iff (add_pos hi.1 hi.2).ne').2
  nlinarith only[he]

theorem localRate_eq_cost_of_pureOpt (i:Fin m)(hi:w.active i)(hs:c.s i=c.pureOpt i):
    c.localRate i=chooseExp (w.alpha i+w.beta i) (w.beta i):=by
  rw[c.cost_expansion i hi]
  have ha:c.A i=w.alpha i*w.alpha i/(w.alpha i+w.beta i):=by
    unfold A;rw[hs,c.residual_pure_alpha i hi]
  have hb:c.B i=w.beta i*w.beta i/(w.alpha i+w.beta i):=by
    unfold B;rw[hs,c.residual_pure_beta i hi]
  have h1:w.alpha i/c.A i=(w.alpha i+w.beta i)/w.alpha i:=by
    rw[ha]
    field_simp[hi.1.ne',(add_pos hi.1 hi.2).ne'] <;> ring
  have h2:w.beta i/c.B i=(w.alpha i+w.beta i)/w.beta i:=by
    rw[hb]
    field_simp[hi.2.ne',(add_pos hi.1 hi.2).ne'] <;> ring
  unfold localRate logA logB
  rw[h1,h2]

theorem rate_eq_cost_of_at_most_one (h:¬∃i j:Fin m,w.active i∧w.active j∧i≠j):
    c.rate=w.cost:=by
  unfold rate Weights.cost
  apply sum_congr rfl
  intro i _
  by_cases hi:w.active i
  · have ho (j:Fin m)(hj:j≠i):¬w.active j:=fun hjp=>h ⟨i,j,hi,hjp,Ne.symm hj⟩
    exact c.localRate_eq_cost_of_pureOpt i hi (c.only_active_pureOpt i hi ho)
  · rw[c.localRate_zero i (c.zero_if_inactive i hi),costTerm_zero_if_inactive i hi]

end Root

theorem distillRate_nonneg (w:Weights m):0≤distillRate w:=by
  by_cases h:w.entangled
  · let c:=Classical.choice (root_exists w h)
    rw[distillRate_root h c]
    exact c.rate_nonneg
  · rw[distillRate_zero h]

theorem distillRate_le_cost (w:Weights m):distillRate w≤w.cost:=by
  by_cases h:w.entangled
  · let c:=Classical.choice (root_exists w h)
    rw[distillRate_root h c]
    exact c.rate_le_cost
  · rw[distillRate_zero h,cost_zero_of_no_active w h]

theorem exact_irreversibility (w:Weights m):
    distillRate w<w.cost↔∃i j:Fin m,w.active i∧w.active j∧i≠j:=by
  constructor
  · intro h
    by_contra! hn
    by_cases hw:w.entangled
    · let c:=Classical.choice (root_exists w hw)
      rw[distillRate_root hw c] at h
      have hn':¬∃i j:Fin m,w.active i∧w.active j∧i≠j:=by
        rintro ⟨i,j,hi,hj,hij⟩
        exact hij (hn i j hi hj)
      exact (not_lt_of_ge (c.rate_eq_cost_of_at_most_one hn').ge) h
    · rw[distillRate_zero hw,cost_zero_of_no_active w hw] at h
      exact (lt_irrefl _ h)
  · rintro ⟨i,j,hi,hj,hij⟩
    have hw:w.entangled:=⟨i,hi⟩
    let c:=Classical.choice (root_exists w hw)
    rw[distillRate_root hw c]
    exact c.rate_lt_cost_of_two i j hi hj hij

theorem cross_root_formula (w:Weights m)(hw:w.entangled):
    ∃c:Root w,distillRate w=c.rate∧∀d:Root w,d.S=c.S∧d.s=c.s:=by
  let c:=Classical.choice (root_exists w hw)
  exact ⟨c,distillRate_root hw c,fun d=>⟨root_unique_S d c,root_unique_coordinates d c⟩⟩

/-- Complete operational formula for arbitrary finite nonnegative
orientation profiles. Distillation permits arbitrary physical
completely PPT-preserving CPTP maps; dilution has a converse for
all such maps and attainment by explicit one-way LOCC. Both
errors use actual quantum effects on the original tensor spaces.

This statement does NOT include the separate mathematical-only
relative-entropy/Rains calculations. -/
theorem cross_operational_complete (w:Weights m):
    (∀R:ℝ,DistillAchievable w R↔R≤distillRate w)∧
    (∀R:ℝ,(CostAchievable w R↔w.cost≤R)∧(OneWayCostAchievable w R↔w.cost≤R))∧
    (0≤distillRate w∧distillRate w≤w.cost)∧
    (distillRate w<w.cost↔∃i j:Fin m,w.active i∧w.active j∧i≠j):=
  ⟨cross_distillable_exact w,cross_cost_exact w,
    ⟨distillRate_nonneg w,distillRate_le_cost w⟩,exact_irreversibility w⟩

#print axioms cross_root_formula
#print axioms exact_irreversibility
#print axioms cross_operational_complete
end
end Cross
end General
end PlatypusPPT
