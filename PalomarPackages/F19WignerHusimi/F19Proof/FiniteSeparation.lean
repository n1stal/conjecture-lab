module
public import F19Proof.PairLocalization
@[expose] public section
namespace F19
noncomputable section
open MeasureTheory Finset Complex Set
open scoped BigOperators
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 600000

/-- At some finite positive separation, the actual pure Gaussian
superposition has Wigner L1 mass larger than the complete upper bound on its
Husimi expression. The strict margin uses only off-diagonal pair mass. -/
theorem finite_separation (n:ℕ):
    ∃R:ℝ,0<R ∧ 144*Ls^3<wignerNorm (sumPacket n R):=by
  classical
  let D:=∑p∈upperPairs,pairW p
  let ε:ℝ:=(D-144*Ls^3)/1000
  have hD:144*Ls^3<D:=scalar_pair_margin
  have hε:0<ε:=by unfold ε; linarith
  choose L hL htail using fun p:PIndex=>
    tail_small (pairH n p) (pairH_integrable n p) 0 ε hε
  choose M hM hmass using fun p:PIndex=>
    phase_avg_lower (pairH n p) (pairH_integrable n p) (pairH_continuous n p) 0 ε hε
  let L0:ℝ:=1+∑p:PIndex,L p
  let M0:ℝ:=1+∑p:PIndex,M p
  let R:ℝ:=4*L0+M0+1
  have hL0:0<L0:=by
    have h:0≤∑p:PIndex,L p:=Finset.sum_nonneg fun p hp=>(hL p).le
    unfold L0; linarith
  have hM0:0<M0:=by
    have h:0≤∑p:PIndex,M p:=Finset.sum_nonneg fun p hp=>(hM p).le
    unfold M0; linarith
  have hR:0<R:=by unfold R; linarith
  have hLR:4*L0≤R:=by unfold R; linarith
  have hLu (p:PIndex):L p≤L0:=by
    unfold L0
    have he:=Finset.single_le_sum (s:=univ) (fun j hj=>(hL j).le) (Finset.mem_univ p)
    linarith
  have hMu (p:PIndex):M p<R:=by
    have he:=Finset.single_le_sum (s:=univ) (fun j hj=>(hM j).le) (Finset.mem_univ p)
    have hh:M p<M0:=by unfold M0; linarith
    unfold R; linarith
  have hpairMass (p:PIndex):
      pairW p-2*ε≤∫r,‖pairG n R p r‖:=by
    by_cases hp:p.1<p.2
    · have hf: M p < |frequency R p|:=(hMu p).trans_le (frequency_gap R hR p hp.ne)
      have hm:=hmass p (frequency R p) hf
      rw [pairH_norm] at hm
      rw [pairG_off_mass n R p hp.ne]
      unfold pairW
      simp only [hp,ite_true]
      have hh:=mul_le_mul_of_nonneg_left hm (by norm_num:(0:ℝ)≤2)
      convert hh using 1 <;> ring
    · have hm:0≤∫r,‖pairG n R p r‖:=integral_nonneg fun _=>norm_nonneg _
      unfold pairW
      simp only [hp,ite_false]
      linarith
  have hpairTail (p:PIndex):
      (∫r in (slab n R L0 p)ᶜ,‖pairG n R p r‖)≤2*ε:=by
    have ht:=htail p L0 (hLu p)
    exact (pair_tail_bound n R L0 p).trans
      (mul_le_mul_of_nonneg_left ht (by norm_num))
  have hloc:=localized_norm_sum volume upperPairs (pairG n R) (slab n R L0)
    (fun p hp=>pairG_integrable n R p) (fun p hp=>slab_measurable n R L0 p)
    (fun p hp q hq hne=>slab_disjoint n R L0 hR hLR p q hp hq hne)
  have hwhole := hloc.trans (sum_wigner_mass_dominates n R)
  have hsum := Finset.sum_le_sum (s:=upperPairs) (fun p hp=>show
      pairW p-6*ε≤(∫r,‖pairG n R p r‖)-2*(∫r in (slab n R L0 p)ᶜ,‖pairG n R p r‖) from
          by linarith [hpairMass p,hpairTail p])
  have hfin:=hsum.trans hwhole
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at hfin
  have hcard:(upperPairs.card:ℝ)≤144:=by exact_mod_cast upperPairs_card_le
  have hbudget: (upperPairs.card:ℝ)*(6*ε)≤864*ε:=by
    have hh:=mul_le_mul_of_nonneg_right hcard (by positivity:0≤6*ε)
    linarith
  have he:1000*ε=D-144*Ls^3:=by unfold ε; ring
  refine ⟨R,hR,?_⟩
  change D-(upperPairs.card:ℝ)*(6*ε)≤wignerNorm (sumPacket n R) at hfin
  linarith

theorem physical_finite_violation (n:ℕ):
    ∃R:ℝ,0<R ∧ ((4:ℝ)^(n+3))⁻¹*coherentNorm (sumPacket n R)^2 <
        wignerNorm (sumPacket n R):=by
  obtain ⟨R,hR,hW⟩:=finite_separation n
  refine ⟨R,hR,?_⟩
  have hN:=sum_coh_upper n R
  rw [inv_pow] at hN
  exact hN.trans_lt hW

end
end F19
