module
public import PureCollective
public import PurePhysical
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fintype.Pi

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

/-- The actual N-fold complex tensor-power ket, indexed by all basis
words, reindexed only to a finite Euclidean coordinate space. -/
def tensorPowerKet {m d:ℕ}(N:ℕ)(ψ:Fin m→Hilbert d)(i:Fin m):
    Hilbert (Fintype.card (Fin N→Fin d)) :=
  WithLp.toLp 2 (fun a=>∏ t:Fin N,ψ i (((Fintype.equivFin (Fin N→Fin d)).symm a) t))

theorem tensorPowerGram {m d:ℕ}(ψ:Fin m→Hilbert d)(N:ℕ):
    actualGram (tensorPowerKet N ψ)=powerGram (actualGram ψ) N := by
  classical
  funext i j
  unfold actualGram powerGram tensorPowerKet
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct]
  let e:=Fintype.equivFin (Fin N→Fin d)
  have he:(∑ a:Fin (Fintype.card (Fin N→Fin d)),
      (∏ t:Fin N,ψ j ((e.symm a) t))*star (∏ t:Fin N,ψ i ((e.symm a) t)))=
      ∑ w:Fin N→Fin d,(∏t:Fin N,ψ j (w t))*star (∏t:Fin N,ψ i (w t)) := by
    apply Fintype.sum_equiv e.symm
    intro a
    rfl
  change (∑ a:Fin (Fintype.card (Fin N→Fin d)),
      (∏t:Fin N,ψ j ((e.symm a) t))*star (∏t:Fin N,ψ i ((e.symm a) t)))=_
  rw [he]
  have hprod(w:Fin N→Fin d):
      (∏t:Fin N,ψ j (w t))*star (∏t:Fin N,ψ i (w t))=
      ∏t:Fin N,ψ j (w t)*star (ψ i (w t)) := by
    rw [star_prod,←prod_mul_distrib]
  simp_rw [hprod]
  calc
    _=∏t:Fin N,∑ k:Fin d,ψ j k*star (ψ i k):=
      (Fintype.prod_sum (fun (_:Fin N) (k:Fin d)=>ψ j k*star (ψ i k))).symm
    _=(∑k:Fin d,ψ j k*star (ψ i k))^N:=by simp
    _=⟪ψ i,ψ j⟫_ℂ^N:=by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      rfl

variable {m d:ℕ}[NeZero m]

/-- The actual normalized individual-copy error infimum. Every local
matrix POVM is included by weightedOfPOVM_born; every constructive
weighted node is physically realized on the prior-active signal span
by weightedStep_physical, without retaining the residual register.
All possible finite classical outcome alphabets and adaptive choices
are included. -/
def physicalLocalNormalized (ψ:Fin m→Hilbert d)(r:ℝ)(N:ℕ):ℝ :=
  sInf (Set.range (fun P:Plan (actualGram ψ) N (uniformPrior m)=>
    total mapError P/r^(2*N)))

/-- The normalized collective error infimum of arbitrary finite
physical POVMs on the actual tensor-power signal states. -/
def physicalCollectiveNormalized (ψ:Fin m→Hilbert d)(r:ℝ)(N:ℕ):ℝ :=
  sInf (Set.range (fun M:WeightedStep (actualGram (tensorPowerKet N ψ)) (uniformPrior m)=>
    collectiveError M/r^(2*N)))

lemma physicalLocal_eq (ψ:Fin m→Hilbert d){r:ℝ}
    (h:actualGram ψ=negativeGram m r):
    physicalLocalNormalized ψ r=localNormalized (m:=m) r := by
  funext N
  unfold physicalLocalNormalized localNormalized localErrorValues
  rw [h]

lemma physicalCollective_eq (ψ:Fin m→Hilbert d){r:ℝ}
    (h:actualGram ψ=negativeGram m r):
    physicalCollectiveNormalized ψ r=collectiveNormalized (m:=m) r := by
  funext N
  unfold physicalCollectiveNormalized collectiveNormalized collectiveValues
  rw [tensorPowerGram,h]

/-- The intended complete physical all-cardinality endpoint:
for every real negative equi-overlap parameter in its admissible
range, and every actual complex pure-state realization, the
independent adaptive and collective normalized errors converge with
the displayed exact constants and ratio m−1. The formal model
covers arbitrary finite-outcome POVMs; the companion manuscript
explains the ordinary trace-measure refinement for general outcomes. -/
theorem pure_negative_actual_full (hm:2≤m)(ψ:Fin m→Hilbert d){r:ℝ}(hr:0<r)(hr1:r<1)
    (hre:r≤1/((m-1:ℕ):ℝ))(hGram:actualGram ψ=negativeGram m r):
    (∀i:Fin m,‖ψ i‖=1) ∧
    Tendsto (physicalLocalNormalized ψ r) atTop
      (𝓝 (((m-1:ℕ):ℝ)^2/4)) ∧
    Tendsto (physicalCollectiveNormalized ψ r) atTop
      (𝓝 (((m-1:ℕ):ℝ)/4)) ∧
    Tendsto (fun N:ℕ=>physicalLocalNormalized ψ r N/physicalCollectiveNormalized ψ r N)
      atTop (𝓝 (((m-1:ℕ):ℝ))) := by
  have hn(i:Fin m):‖ψ i‖=1:=by
    have h:=congrArg (fun Γ:Gram m=>Γ i i) hGram
    change ⟪ψ i,ψ i⟫_ℂ=negativeGram m r i i at h
    rw [negativeGram_unit m r i] at h
    have he:((‖ψ i‖^2:ℝ):ℂ)=⟪ψ i,ψ i⟫_ℂ:=by
      rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
      rfl
    have hh:((‖ψ i‖^2:ℝ):ℂ)=((1:ℝ):ℂ):=he.trans (h.trans (by simp))
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1)).mp
      (by simpa using Complex.ofReal_injective hh)
  rw [physicalLocal_eq ψ hGram,physicalCollective_eq ψ hGram]
  have hL:=local_prefactor_limit hm hr hr1 hre
  have hC:=collective_prefactor_limit hm hr hr1 hre
  have hp:0<((m-1:ℕ):ℝ):=by exact_mod_cast (show 0<m-1 by omega)
  have hden:(((m-1:ℕ):ℝ)/4)≠0:=ne_of_gt (by positivity)
  have hR:=hL.div hC hden
  have he:target m/(((m-1:ℕ):ℝ)/4)=((m-1:ℕ):ℝ):=by
    unfold target
    field_simp <;> ring
  rw [he] at hR
  exact ⟨hn,hL,hC,hR⟩

#print axioms tensorPowerGram
#print axioms pure_negative_actual_full
end PurePrefactor
end

