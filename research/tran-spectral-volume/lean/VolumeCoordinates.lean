module
public import VolumeEdges
public import VolumeProbability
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
set_option maxHeartbeats 2800000

def zGaps(m n:ℕ)(z:Coords (physDim m n-1)):Fin (physDim m n-1)→ℝ:=
  fun i=>z i/(gapIndex i:ℝ)
def zMin(m n:ℕ)(z:Coords (physDim m n-1)):ℝ:=slack z/(physDim m n:ℝ)
def zSpectrum(m n:ℕ)(z:Coords (physDim m n-1)):Fin (physDim m n)→ℝ:=
  gapSpectrum (zMin m n z) (zGaps m n z)

def asSet(m n:ℕ):Set (Coords (physDim m n-1)):=
  {z|z∈simplex (physDim m n-1)∧absSep (zSpectrum m n z)}
def apptSet(m n:ℕ):Set (Coords (physDim m n-1)):=
  {z|z∈simplex (physDim m n-1)∧absPPT (zSpectrum m n z)}
/-- Complete absolute separability uses the established
max/min spectral-ratio characterization of Kondra et al. -/
def casSet(m n:ℕ):Set (Coords (physDim m n-1)):=
  {z|z∈simplex (physDim m n-1)∧alpha m*(∑i,zGaps m n z i)≤ zMin m n z}

def casRate(m n:ℕ)(i:Fin (physDim m n-1)):ℝ:=(gapIndex i:ℝ)+(physDim m n:ℝ)*alpha m
def casCoeff(m n:ℕ)(i:Fin (physDim m n-1)):ℝ:=casRate m n i/(gapIndex i:ℝ)
def outerSet(m n:ℕ):Set (Coords (physDim m n-1)):=
  diagScale (outerCoeff m n) ⁻¹' simplex (physDim m n-1)
def outerVolume(m n:ℕ):ℝ:=(∏i,outerCoeff m n i)⁻¹

def volAS(m n:ℕ):ℝ:=volume.real (asSet m n)/simplexMass (physDim m n-1)
def volAPPT(m n:ℕ):ℝ:=volume.real (apptSet m n)/simplexMass (physDim m n-1)
def volCAS(m n:ℕ):ℝ:=volume.real (casSet m n)/simplexMass (physDim m n-1)

theorem physDim_pos {m n:ℕ}(hm:2≤ m)(hmn:m≤ n):0<physDim m n:=by
  rw [dim_eq];positivity [show 0<m by omega,show 0<n by omega]
theorem physDim_ge_four {m n:ℕ}(hm:2≤ m)(hmn:m≤ n):4≤ physDim m n:=by
  rw [dim_eq]
  have h:2≤ n:=hm.trans hmn
  nlinarith

theorem casCoeff_pos{m n:ℕ}(hm:2≤ m)(i:Fin (physDim m n-1)):0<casCoeff m n i:=by
  unfold casCoeff casRate
  have jp:0<(gapIndex i:ℝ):=by exact_mod_cast gapIndex_pos i
  have a:=alpha_pos hm
  exact div_pos (add_pos_of_pos_of_nonneg jp (by positivity)) jp

theorem scale_gap_value{m n:ℕ}(z:Coords (physDim m n-1))(i:Fin (physDim m n-1)):
    diagScale (outerCoeff m n) z i=outerRate m n i*zGaps m n z i:=by
  simp [diagScale,outerCoeff,zGaps,div_mul_eq_mul_div,mul_div_assoc]

theorem outerSlack_eq {m n:ℕ}(hm:2≤ m)(hmn:m≤ n)(z:Coords (physDim m n-1)):
    slack (diagScale (outerCoeff m n) z)=
      (physDim m n:ℝ)*(zMin m n z-gapB m (physDim m n) (zGaps m n z)):=by
  let D:=physDim m n
  let g:=zGaps m n z
  have dp:0<(D:ℝ):=by exact_mod_cast physDim_pos hm hmn
  have p(i:Fin (D-1)):diagScale (outerCoeff m n) z i=
      z i+(D:ℝ)*(gapH m D (gapIndex i)/(m:ℝ)*g i):=by
    rw [scale_gap_value]
    unfold outerRate
    change ((gapIndex i:ℝ)+(D:ℝ)*gapH m D (gapIndex i)/(m:ℝ))*g i=_
    have jn:(gapIndex i:ℝ)≠0:=by exact_mod_cast (gapIndex_pos i).ne'
    have jg:(gapIndex i:ℝ)*g i=z i:=by dsimp [g,zGaps];field_simp [jn]
    calc
      _=(gapIndex i:ℝ)*g i+(D:ℝ)*(gapH m D (gapIndex i)/(m:ℝ)*g i):=by ring
      _=_:=by rw [jg]
  unfold slack
  simp_rw [p]
  rw [sum_add_distrib,←Finset.mul_sum]
  change 1-((∑i,z i)+(D:ℝ)*gapB m D g)= (D:ℝ)*((1-∑i,z i)/(D:ℝ)-gapB m D g)
  field_simp
  ring

theorem casSlack_eq {m n:ℕ}(hm:2≤ m)(hmn:m≤ n)(z:Coords (physDim m n-1)):
    slack (diagScale (casCoeff m n) z)=
      (physDim m n:ℝ)*(zMin m n z-alpha m*(∑i,zGaps m n z i)):=by
  let D:=physDim m n
  let g:=zGaps m n z
  have dp:0<(D:ℝ):=by exact_mod_cast physDim_pos hm hmn
  have p(i:Fin (D-1)):diagScale (casCoeff m n) z i=z i+(D:ℝ)*alpha m*g i:=by
    unfold diagScale casCoeff casRate
    have jn:(gapIndex i:ℝ)≠0:=by exact_mod_cast (gapIndex_pos i).ne'
    dsimp [g,zGaps]
    field_simp [jn] <;> ring
  unfold slack
  simp_rw [p]
  rw [sum_add_distrib,←Finset.mul_sum]
  change 1-((∑i,z i)+(D:ℝ)*alpha m*(∑i,g i))=
    (D:ℝ)*((1-∑i,z i)/(D:ℝ)-alpha m*(∑i,g i))
  field_simp
  ring

theorem scale_nonneg_iff{N:ℕ}{r z:Coords N}(hr:∀i,0<r i):
    (∀i,0≤ diagScale r z i)↔∀i,0≤ z i:=by
  constructor
  · intro h i;exact nonneg_of_mul_nonneg_right (h i) (hr i)
  · intro h i;exact mul_nonneg (hr i).le (h i)

theorem zGaps_nonneg{m n:ℕ}{z:Coords (physDim m n-1)}(hz:∀i,0≤ z i):∀i,0≤ zGaps m n z i:=
  fun i=>div_nonneg (hz i) (by exact_mod_cast (gapIndex_pos i).le)

theorem asSet_sub_apptSet(m n:ℕ):asSet m n⊆apptSet m n:=by
  intro z hz
  exact ⟨hz.1,absSep_imp_absPPT hz.2⟩

theorem apptSet_sub_outerSet{m n:ℕ}(hm:2≤ m)(hmn:m≤ n):apptSet m n⊆outerSet m n:=by
  intro z hz
  have b:=absolutePPT_gap_necessary hm hmn _ _ hz.2
  exact ⟨(scale_nonneg_iff (coeff_pos hm hmn)).2 hz.1.1,by
    apply sub_nonneg.mp
    change 0≤ slack (diagScale (outerCoeff m n) z)
    rw [outerSlack_eq hm hmn]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr b)⟩

theorem casSet_eq{m n:ℕ}(hm:2≤ m)(hmn:m≤ n):
    casSet m n=diagScale (casCoeff m n) ⁻¹' simplex (physDim m n-1):=by
  ext z
  constructor
  · intro hz
    exact ⟨(scale_nonneg_iff (casCoeff_pos (n:=n) hm)).2 hz.1.1,by
      apply sub_nonneg.mp
      change 0≤ slack (diagScale (casCoeff m n) z)
      rw [casSlack_eq hm hmn]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hz.2)⟩
  · intro hz
    have z0:∀i,0≤ z i:=(scale_nonneg_iff (casCoeff_pos (n:=n) hm)).1 hz.1
    have s0:0≤ slack (diagScale (casCoeff m n) z):=sub_nonneg.mpr hz.2
    rw [casSlack_eq hm hmn] at s0
    have dp:0<(physDim m n:ℝ):=by exact_mod_cast physDim_pos hm hmn
    have h:=sub_nonneg.mp (nonneg_of_mul_nonneg_right s0 dp)
    have b0:0≤ zMin m n z:=(mul_nonneg (alpha_pos hm).le (sum_nonneg fun i _=>zGaps_nonneg z0 i)).trans h
    have zz0:0≤slack z:=by
      have e:0≤slack z/(physDim m n:ℝ):=b0
      simpa only [zero_mul] using (le_div_iff₀ dp).mp e
    exact ⟨⟨z0,sub_nonneg.mp zz0⟩,h⟩

theorem scaled_simplex_ne_top{N:ℕ}(r:Coords N)(hr:∀i,0<r i):
    volume (diagScale r ⁻¹' simplex N)≠⊤:=by
  have sub:diagScale r ⁻¹' simplex N⊆Icc (0:Coords N) (fun i=>(r i)⁻¹):=by
    intro z hz
    refine ⟨(scale_nonneg_iff hr).1 hz.1,?_⟩
    intro i
    have h:diagScale r z i≤1:=(single_le_sum (fun j _=>hz.1 j) (mem_univ i)).trans hz.2
    have e:z i≤1/r i:=(le_div_iff₀ (hr i)).2 (by simpa only [diagScale,mul_comm] using h)
    simpa [one_div] using e
  apply ne_top_of_le_ne_top _ (measure_mono sub)
  rw [Real.volume_Icc_pi]
  exact ENNReal.prod_ne_top (fun i _=>ENNReal.ofReal_ne_top)

theorem outerVolume_pos{m n:ℕ}(hm:2≤ m)(hmn:m≤ n):0<outerVolume m n:=
  inv_pos.mpr (prod_pos fun i _=>coeff_pos hm hmn i)

theorem volCAS_eq{m n:ℕ}(hm:2≤ m)(hmn:m≤ n):
    volCAS m n=(∏i,casCoeff m n i)⁻¹:=by
  unfold volCAS
  rw [casSet_eq hm hmn,diagScale_vol_preimage _ (casCoeff_pos hm) (simplex_measurable _)]
  change (∏i,casCoeff m n i)⁻¹*simplexMass (physDim m n-1)/simplexMass (physDim m n-1)=_
  exact mul_div_cancel_right₀ _ (ne_of_gt (simplexMass_pos (physDim m n-1)))

theorem volCAS_pos{m n:ℕ}(hm:2≤ m)(hmn:m≤ n):0<volCAS m n:=by
  rw [volCAS_eq hm hmn]
  exact inv_pos.mpr (prod_pos fun i _=>casCoeff_pos hm i)

theorem vol_upper_chain{m n:ℕ}(hm:2≤ m)(hmn:m≤ n):
    volAS m n≤ volAPPT m n ∧ volAPPT m n≤ outerVolume m n:=by
  have top:volume (apptSet m n)≠⊤:=measure_ne_top_of_subset (fun z hz=>hz.1) (simplex_measure_ne_top _)
  have le1:=measureReal_mono (asSet_sub_apptSet m n) top
  have le2:=measureReal_mono (apptSet_sub_outerSet hm hmn) (scaled_simplex_ne_top _ (coeff_pos hm hmn))
  change volume.real (apptSet m n)≤ volume.real (diagScale (outerCoeff m n) ⁻¹' simplex _) at le2
  rw [diagScale_vol_preimage _ (coeff_pos hm hmn) (simplex_measurable _)] at le2
  refine ⟨div_le_div_of_nonneg_right le1 (simplexMass_pos _).le,?_⟩
  unfold volAPPT outerVolume
  exact (div_le_iff₀ (simplexMass_pos _)).2 le2

#print axioms outerSlack_eq
#print axioms casSet_eq
#print axioms vol_upper_chain
end
end AbsoluteVolume
