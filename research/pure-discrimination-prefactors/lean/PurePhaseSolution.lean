module
public import PurePhaseCollective

@[expose] public section
noncomputable section
namespace PurePrefactor
open scoped BigOperators InnerProductSpace Topology
open Filter Set
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

variable {m d:ℕ}[NeZero m]

/-- Actual arbitrary-phase equi-overlap lower theorem. This exact
optimization uses all finite-outcome complex PSD complete matrix
POVMs, actual tensor-power kets and adaptive fresh-copy classical
histories, as in the verified raw representation bridge. The
collective coefficient is exact without any small-overlap premise;
the local lower is valid at every 0<r<1, also if it diverges. -/
theorem pure_equi_matrix_actual_all_lower (hm:2≤m)(ψ:Fin m→Hilbert d){r:ℝ}
    (hr:0<r)(hr1:r<1)(hn:∀i:Fin m,‖ψ i‖=1)
    (hov:∀i j:Fin m,i≠j→‖⟪ψ i,ψ j⟫_ℂ‖=r):
    Tendsto (rawCollectiveNormalized ψ r) atTop (𝓝 (((m-1:ℕ):ℝ)/4)) ∧
    (∀ε:ℝ,0<ε→∃ N0:ℕ,∀N≥N0,
      ((m-1:ℕ):ℝ)^2/4-ε≤rawLocalNormalized ψ r N) := by
  have hu:=actualGram_unit ψ hn
  have hNon(N:ℕ):Nonempty (Plan (actualGram ψ) N (uniformPrior m)):=
    ⟨phaseDummyPlan ψ N (uniformPrior m)⟩
  rw [rawCollective_eq,phasePhysicalCollective_eq,rawLocal_eq,phasePhysicalLocal_eq]
  constructor
  · exact phase_collective_prefactor_limit hm ψ hr hr1 hu hov
  · intro ε he
    exact phase_local_eventual_lower hm hr hr1 hu hov hNon he

/-- Whole all-phase, all-cardinality small-overlap family, actual
uniform independent adaptive and collective discrimination.
No condition on phases, no real-Gram hypothesis and no restriction to
linearly independent states. -/
theorem pure_equi_matrix_actual_full (hm:2≤m)(ψ:Fin m→Hilbert d){r:ℝ}
    (hr:0<r)(hr1:r<1)(hre:r≤1/((m-1:ℕ):ℝ))
    (hn:∀i:Fin m,‖ψ i‖=1)
    (hov:∀i j:Fin m,i≠j→‖⟪ψ i,ψ j⟫_ℂ‖=r):
    Tendsto (rawLocalNormalized ψ r) atTop (𝓝 (((m-1:ℕ):ℝ)^2/4)) ∧
    Tendsto (rawCollectiveNormalized ψ r) atTop (𝓝 (((m-1:ℕ):ℝ)/4)) ∧
    Tendsto (fun N:ℕ=>rawLocalNormalized ψ r N/rawCollectiveNormalized ψ r N)
      atTop (𝓝 (((m-1:ℕ):ℝ))) := by
  have hu:=actualGram_unit ψ hn
  have hh:=actualGram_herm ψ
  have hNon(N:ℕ):Nonempty (Plan (actualGram ψ) N (uniformPrior m)):=
    ⟨phaseDummyPlan ψ N (uniformPrior m)⟩
  rw [rawCollective_eq,phasePhysicalCollective_eq,rawLocal_eq,phasePhysicalLocal_eq]
  have hL:=phase_local_prefactor_limit hm hr hr1 hre hu hh hov hNon
  have hC:=phase_collective_prefactor_limit hm ψ hr hr1 hu hov
  have hp:0<((m-1:ℕ):ℝ):=by exact_mod_cast (show 0<m-1 by omega)
  have hden:(((m-1:ℕ):ℝ)/4)≠0:=ne_of_gt (by positivity)
  have hR:=hL.div hC hden
  have he:target m/(((m-1:ℕ):ℝ)/4)=((m-1:ℕ):ℝ):=by
    unfold target
    field_simp <;> ring
  rw [he] at hR
  exact ⟨hL,hC,hR⟩

#print axioms pure_equi_matrix_actual_all_lower
#print axioms pure_equi_matrix_actual_full
end PurePrefactor
end

