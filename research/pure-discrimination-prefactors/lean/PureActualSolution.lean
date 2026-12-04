module
public import PureSolution
public import PureRawPlan

@[expose] public section
noncomputable section
namespace PurePrefactor
open scoped BigOperators InnerProductSpace Topology
open Filter Set Finset
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

variable {m d:ℕ}[NeZero m]

lemma mapError_zero : mapError (fun _ : Fin m=>0)=0 := by simp [mapError,mass]

def rawLocalNormalized (ψ:Fin m→Hilbert d)(r:ℝ)(N:ℕ):ℝ :=
  sInf (Set.range (fun P:MatrixPlan ψ N (uniformPrior m)=>matrixTotal mapError P/r^(2*N)))

def rawCollectiveNormalized (ψ:Fin m→Hilbert d)(r:ℝ)(N:ℕ):ℝ :=
  sInf (Set.range (fun E : Σ k:ℕ,PhysicalPOVM (Fintype.card (Fin N→Fin d)) k=>
    (∑y:Fin E.1,mapError (actualPosterior E.2 (tensorPowerKet N ψ) (uniformPrior m) y))/r^(2*N)))

theorem rawLocal_eq (ψ:Fin m→Hilbert d)(r:ℝ):
    rawLocalNormalized ψ r=physicalLocalNormalized ψ r := by
  funext N
  unfold rawLocalNormalized physicalLocalNormalized
  congr 1
  ext q
  constructor
  · rintro ⟨P,rfl⟩
    obtain ⟨Q,hQ⟩:=matrixPlan_weighted P
    exact ⟨Q,by
      change total mapError Q/r^(2*N)=matrixTotal mapError P/r^(2*N)
      rw [hQ]⟩
  · rintro ⟨P,rfl⟩
    obtain ⟨Q,hQ⟩:=weightedPlan_matrix P
    exact ⟨Q,by
      change matrixTotal mapError Q/r^(2*N)=total mapError P/r^(2*N)
      rw [hQ mapError mapError_zero]⟩

theorem rawCollective_eq (ψ:Fin m→Hilbert d)(r:ℝ):
    rawCollectiveNormalized ψ r=physicalCollectiveNormalized ψ r := by
  funext N
  unfold rawCollectiveNormalized physicalCollectiveNormalized
  congr 1
  ext q
  constructor
  · rintro ⟨⟨k,E⟩,rfl⟩
    refine ⟨weightedOfPOVM E (tensorPowerKet N ψ) (uniformPrior m),?_⟩
    change (∑y:Fin k,mapError (posterior (weightedOfPOVM E (tensorPowerKet N ψ) (uniformPrior m)) y))/r^(2*N)=
      (∑y:Fin k,mapError (actualPosterior E (tensorPowerKet N ψ) (uniformPrior m) y))/r^(2*N)
    congr 1
    apply sum_congr rfl
    intro y _
    rw [actualPosterior_eq]
  · rintro ⟨M,rfl⟩
    obtain ⟨E,hE,hz⟩:=weightedStep_full_POVM (tensorPowerKet N ψ) (uniformPrior m) M
    refine ⟨⟨_,E⟩,?_⟩
    change (∑y:Fin (M.outcomes+1),mapError (actualPosterior E (tensorPowerKet N ψ) (uniformPrior m) y))/r^(2*N)=
      (∑y:Fin M.outcomes,mapError (posterior M y))/r^(2*N)
    congr 1
    rw [Fin.sum_univ_castSucc]
    have h0:actualPosterior E (tensorPowerKet N ψ) (uniformPrior m)
        (Fin.last M.outcomes)=(fun _=>0):=funext hz
    rw [h0,mapError_zero,add_zero]
    apply sum_congr rfl
    intro y _
    congr 1
    exact funext (hE y)

/-- Complete actual finite-outcome quantum-measurement version.
All matrices are arbitrary complex PSD POVM effects; all probability
updates are literal Born contractions. The local infimum includes all
finite adaptive classical-history trees; the collective infimum
includes all finite matrix POVMs on the full tensor-power kets.
Finite/nonzero prior support and arbitrary constructive Gram rows
are linked to this model by exact two-way realization. -/
theorem pure_negative_matrix_actual_full (hm:2≤m)(ψ:Fin m→Hilbert d){r:ℝ}
    (hr:0<r)(hr1:r<1)(hre:r≤1/((m-1:ℕ):ℝ))(hGram:actualGram ψ=negativeGram m r):
    (∀i:Fin m,‖ψ i‖=1) ∧
    Tendsto (rawLocalNormalized ψ r) atTop (𝓝 (((m-1:ℕ):ℝ)^2/4)) ∧
    Tendsto (rawCollectiveNormalized ψ r) atTop (𝓝 (((m-1:ℕ):ℝ)/4)) ∧
    Tendsto (fun N:ℕ=>rawLocalNormalized ψ r N/rawCollectiveNormalized ψ r N)
      atTop (𝓝 (((m-1:ℕ):ℝ))) := by
  rw [rawLocal_eq,rawCollective_eq]
  exact pure_negative_actual_full hm ψ hr hr1 hre hGram

#print axioms rawLocal_eq
#print axioms rawCollective_eq
#print axioms pure_negative_matrix_actual_full
end PurePrefactor
end
