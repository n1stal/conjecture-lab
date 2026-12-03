module
public import VolumeGoodBounds
@[expose] public section
open Finset MeasureTheory Set
open scoped BigOperators ENNReal
namespace AbsoluteVolume
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option maxHeartbeats 3000000

theorem geometricGood_sub_asSet{m n:ℕ}(hm:2≤ m)(hmn:m≤ n){c:ℝ}(hc:0<c)
    (hsmall:((m*m-1:ℕ):ℝ)*(c/(physDim m n:ℝ))≤1/2)
    (hlarge:4*(m:ℝ)^3*((m:ℝ)+1)*c<(physDim m n:ℝ)):
    diagScale (outerCoeff m n) ⁻¹' geometricGood m n c⊆asSet m n:=by
  intro z hz
  let D:=physDim m n
  let g:=zGaps m n z
  let b:=zMin m n z
  let L:=gapL m D g
  let M:=gapM m D g
  let B:=gapB m D g
  let l0:=1/(((m:ℝ)+1)*(D:ℝ))
  let m0:=2*(m:ℝ)^3*c/(D:ℝ)^2
  have mp:0<(m:ℝ):=by exact_mod_cast (show 0<m by omega)
  have m2:(2:ℝ)≤ m:=by exact_mod_cast hm
  have dp:0<(D:ℝ):=by exact_mod_cast physDim_pos hm hmn
  have mD:m*m≤ D:=by dsimp [D];rw [dim_eq];exact Nat.mul_le_mul_left m hmn
  obtain ⟨g0,hL,hM⟩:=actual_gap_bounds hm hmn hc z hz hsmall
  have hL':l0≤ L:=hL
  have hM':M≤ m0:=hM
  have l0p:0<l0:=by dsimp [l0];positivity
  have Lp:0<L:=l0p.trans_le hL'
  have M0:0≤ M:=gapM_nonneg g g0
  have m00:0≤ m0:=M0.trans hM'
  have Blower:alpha m*L-M≤ B:=gapB_lower hm mD g g0
  have m0small:m0<l0/2:=by
    have hp:0<2*((m:ℝ)+1)*(D:ℝ)^2:=by positivity
    apply (mul_lt_mul_iff_left₀ hp).mp
    have e1:m0*(2*((m:ℝ)+1)*(D:ℝ)^2)=4*(m:ℝ)^3*((m:ℝ)+1)*c:=by
      dsimp [m0];field_simp <;> ring
    have e2:l0/2*(2*((m:ℝ)+1)*(D:ℝ)^2)=(D:ℝ):=by
      dsimp [l0];field_simp <;> ring
    rw [e1,e2];exact hlarge
  have alim:(1:ℝ)/2≤ alpha m:=by unfold alpha;linarith
  have al: l0/2≤ alpha m*L:=by
    calc
      _=(1/2:ℝ)*l0:=by ring
      _≤ alpha m*L:=mul_le_mul alim hL' l0p.le (alpha_pos hm).le
  have Bp:0<B:=by linarith only [Blower,hM',m0small,al]
  have slackLower:shellK m*c^2/(D:ℝ)^2≤ slack (diagScale (outerCoeff m n) z):=hz.2.2
  rw [outerSlack_eq hm hmn] at slackLower
  have correction:8*(m:ℝ)^2*M^2/L≤ shellK m*c^2/(D:ℝ)^3:=by
    have sq:M^2≤ m0^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr hM') (add_nonneg M0 m00)]
    calc
      _≤8*(m:ℝ)^2*m0^2/L:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left sq (by positivity)) Lp.le
      _≤8*(m:ℝ)^2*m0^2/l0:=div_le_div_of_nonneg_left (by positivity) l0p hL'
      _=_:=by dsimp [m0,l0,shellK];field_simp <;> ring
  have slackDiff:shellK m*c^2/(D:ℝ)^3≤ b-B:=by
    apply (mul_le_mul_iff_left₀ dp).mp
    have e:shellK m*c^2/(D:ℝ)^3*(D:ℝ)=shellK m*c^2/(D:ℝ)^2:=by field_simp
    rw [e,mul_comm (b-B)];exact slackLower
  have corr0:0≤ shellK m*c^2/(D:ℝ)^3:=by unfold shellK;positivity
  have b0:0≤ b:=by linarith only [Bp,slackDiff,corr0]
  have hbound:B+8*(m:ℝ)^2*M^2/L≤ b:=by linarith only [correction,slackDiff]
  have hw:(diagScale (outerCoeff m n) z)∈simplex (D-1):=hz.1
  have z0:∀i,0≤ z i:=(scale_nonneg_iff (coeff_pos hm hmn)).1 hw.1
  have zsum:(∑i,z i)≤1:=by
    apply sub_nonneg.mp
    change 0≤slack z
    have e:0≤slack z/(D:ℝ):=b0
    simpa only [zero_mul] using (le_div_iff₀ dp).mp e
  exact ⟨⟨z0,zsum⟩,absoluteSep_gap_sufficient hm b g g0 b0 Lp hbound⟩

/-- Exact quantitative lower and upper bounds for actual physical spectral volumes. -/
theorem spectral_volume_sandwich{m n:ℕ}(hm:2≤ m)(hmn:m≤ n){c:ℝ}(hc:0<c)
    (hsmall:((m*m-1:ℕ):ℝ)*(c/(physDim m n:ℝ))≤1/2)
    (hlarge:4*(m:ℝ)^3*((m:ℝ)+1)*c<(physDim m n:ℝ))
    (hcD:c<(physDim m n:ℝ))(ht:shellK m*c^2/(physDim m n:ℝ)^2<1):
    let err:=((m*m-1:ℕ):ℝ)/(1+c/2)+shellK m*c^2/(physDim m n:ℝ)
    1-err≤ volAS m n/outerVolume m n ∧
      volAS m n/outerVolume m n≤ volAPPT m n/outerVolume m n ∧
      volAPPT m n/outerVolume m n≤1:=by
  dsimp
  let D:=physDim m n
  let M:=simplexMass (D-1)
  let Z:=outerVolume m n
  let E:=((m*m-1:ℕ):ℝ)/(1+c/2)+shellK m*c^2/(D:ℝ)
  have mD:m*m≤ D:=by dsimp [D];rw [dim_eq];exact Nat.mul_le_mul_left m hmn
  have d2:2≤ D:=(by decide:2≤4).trans (physDim_ge_four hm hmn)
  have Mp:0<M:=simplexMass_pos _
  have Zp:0<Z:=outerVolume_pos hm hmn
  have K0:0≤ shellK m:=by unfold shellK;positivity
  have hTop:volume (asSet m n)≠⊤:=measure_ne_top_of_subset (fun z hz=>hz.1) (simplex_measure_ne_top _)
  have v:=measureReal_mono (geometricGood_sub_asSet hm hmn hc hsmall hlarge) hTop
  have hMeas:MeasurableSet (geometricGood m n c):=(simplexGood_closed _ _ _).measurableSet
  rw [diagScale_vol_preimage _ (coeff_pos hm hmn) hMeas] at v
  change Z*volume.real (geometricGood m n c)≤ volume.real (asSet m n) at v
  have g:=good_fixed_cutoff_volume d2 (edgeBarySet m D) hc.le K0 hcD ht
  rw [card_edgeBarySet hm mD] at g
  have g':(1-E)*M≤ volume.real (geometricGood m n c):=by
    dsimp [E,M,geometricGood] at *
    convert g using 1 <;> ring
  have lower:(1-E)≤ volAS m n/Z:=by
    apply (le_div_iff₀ Zp).2
    unfold volAS
    apply (le_div_iff₀ Mp).2
    nlinarith only [v,mul_le_mul_of_nonneg_left g' Zp.le]
  obtain ⟨a,p⟩:=vol_upper_chain hm hmn
  refine ⟨lower,div_le_div_of_nonneg_right a Zp.le,?_⟩
  exact (div_le_one Zp).2 p

#print axioms geometricGood_sub_asSet
#print axioms spectral_volume_sandwich
end
end AbsoluteVolume
