module
public import VolumeChartAlgebra
public import VolumeLimit
@[expose] public section
open Finset Matrix MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal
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
set_option maxHeartbeats 3600000

/-- Every invertible affine coordinate chart multiplies the actual Lebesgue
preimage measure by the same positive determinant factor, for all sets. -/
theorem affine_preimage_volume{N:ℕ}(L:Coords N→ₗ[ℝ]Coords N)(hL:Function.Injective L)
    (v:Coords N)(S:Set (Coords N)):
    volume.real ((fun z=> v+L z) ⁻¹' S)=|L.det⁻¹| *volume.real S:=by
  have hd:L.det≠0:=by
    intro h
    exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h) (LinearMap.ker_eq_bot.mpr hL)
  let E:Coords N≃ₗ[ℝ]Coords N:=LinearEquiv.ofBijective L ⟨hL,LinearMap.surjective_of_injective hL⟩
  let Q:=E.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  let T: Set (Coords N):=(fun z:Coords N=> v+z) ⁻¹' S
  have mapq:volume (L ⁻¹' T)=Measure.map L volume T:=by
    exact (Q.map_apply T).symm
  have vv:volume ((fun z=> v+L z) ⁻¹' S)=ENNReal.ofReal |L.det⁻¹| *volume S:=by
    change volume (L ⁻¹' T)=_
    rw [mapq,Real.map_linearMap_volume_pi_eq_smul_volume_pi hd]
    change ENNReal.ofReal |L.det⁻¹| *volume T=_
    unfold T
    rw [measure_preimage_add]
  unfold Measure.real
  rw [vv,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _)]

def chartMatrix(m n:ℕ):Matrix (Fin (physDim m n-1)) (Fin (physDim m n-1)) ℝ:=
  fun i j=>(if i.val< gapIndex j then 1/(gapIndex j:ℝ) else 0)-1/(physDim m n:ℝ)
def chartLinear(m n:ℕ):Coords (physDim m n-1)→ₗ[ℝ]Coords (physDim m n-1):=
  Matrix.toLin' (chartMatrix m n)

theorem orderedChart_affine{m n:ℕ}(z:Coords (physDim m n-1)):
    orderedChart m n z=(fun _=>1/(physDim m n:ℝ))+chartLinear m n z:=by
  funext i
  unfold orderedChart zSpectrum gapSpectrum zMin slack
  change (1-∑j,z j)/(physDim m n:ℝ)+(∑j,if i.val< gapIndex j then zGaps m n z j else 0)=
      1/(physDim m n:ℝ)+(∑j,chartMatrix m n i j*z j)
  unfold chartMatrix
  simp only [sub_mul,sum_sub_distrib,←Finset.mul_sum]
  have e:(∑j,(if i.val< gapIndex j then (1:ℝ)/(gapIndex j:ℝ) else 0)*z j)=
      ∑j,if i.val< gapIndex j then zGaps m n z j else 0:=by
    apply sum_congr rfl;intro j _
    by_cases h:i.val< gapIndex j <;> simp [h,zGaps,div_eq_mul_inv,mul_comm]
  rw [e]
  ring

theorem chartLinear_inj{m n:ℕ}(hm:2≤ m)(hmn:m≤ n):Function.Injective (chartLinear m n):=by
  intro z z' h
  apply orderedChart_inj hm hmn
  rw [orderedChart_affine,orderedChart_affine,h]

theorem orderedChart_vol_preimage{m n:ℕ}(hm:2≤ m)(hmn:m≤ n)(S:Set (Coords (physDim m n-1))):
    volume.real (orderedChart m n ⁻¹' S)=|(chartLinear m n).det⁻¹| *volume.real S:=by
  have e:orderedChart m n=fun z=>(fun _=>1/(physDim m n:ℝ))+chartLinear m n z:=funext orderedChart_affine
  rw [e]
  exact affine_preimage_volume _ (chartLinear_inj hm hmn) _ S

theorem chart_ratio{m n:ℕ}(hm:2≤ m)(hmn:m≤ n)(S T:Set (Coords (physDim m n-1))):
    volume.real (orderedChart m n ⁻¹' S)/volume.real (orderedChart m n ⁻¹' T)=
      volume.real S/volume.real T:=by
  rw [orderedChart_vol_preimage hm hmn,orderedChart_vol_preimage hm hmn]
  have hd:(chartLinear m n).det≠0:=by
    intro h
    exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h) (LinearMap.ker_eq_bot.mpr (chartLinear_inj hm hmn))
  exact mul_div_mul_left _ _ (abs_ne_zero.mpr (inv_ne_zero hd))

/-- Literal trace-one eigenvalue coordinates: the final entry is one minus
the sum of the first D−1 entries. No weighted gap appears in these sets. -/
def orderedRegion(m n:ℕ):Set (Coords (physDim m n-1)):={x|orderedFull x}
def orderedAS(m n:ℕ):Set (Coords (physDim m n-1)):=
  {x|x∈orderedRegion m n∧absSep (completeSpectrum x)}
def orderedAPPT(m n:ℕ):Set (Coords (physDim m n-1)):=
  {x|x∈orderedRegion m n∧absPPT (completeSpectrum x)}

/-- Source CAS spectral ratio without dividing by the smallest eigenvalue.
For trace-one nonnegative spectra and m≥2 this is exactly the max/min ratio
bound (m+1)/(m−1), and forces positive minimum. -/
def spectralCAS{D:ℕ}(m:ℕ)(x:Fin D→ℝ):Prop:=
  ∀r s,alpha m*(x r-x s)≤ x s
def orderedCAS(m n:ℕ):Set (Coords (physDim m n-1)):=
  {x|x∈orderedRegion m n∧spectralCAS m (completeSpectrum x)}

theorem orderedRegion_preimage{m n:ℕ}(hm:2≤ m)(hmn:m≤ n):
    orderedChart m n ⁻¹' orderedRegion m n=simplex (physDim m n-1):=by
  ext z
  exact chart_ordered_iff hm hmn z
theorem orderedAS_preimage{m n:ℕ}(hm:2≤ m)(hmn:m≤ n):
    orderedChart m n ⁻¹' orderedAS m n=asSet m n:=by
  ext z
  change orderedFull (orderedChart m n z)∧absSep (completeSpectrum (orderedChart m n z)) ↔
    z∈simplex _∧absSep (zSpectrum m n z)
  rw [chart_ordered_iff hm hmn,complete_chart hm hmn]
theorem orderedAPPT_preimage{m n:ℕ}(hm:2≤ m)(hmn:m≤ n):
    orderedChart m n ⁻¹' orderedAPPT m n=apptSet m n:=by
  ext z
  change orderedFull (orderedChart m n z)∧absPPT (completeSpectrum (orderedChart m n z)) ↔
    z∈simplex _∧absPPT (zSpectrum m n z)
  rw [chart_ordered_iff hm hmn,complete_chart hm hmn]

theorem CAS_gap_iff{m n:ℕ}(hm:2≤ m)(hmn:m≤ n)(b:ℝ)(g:Coords (physDim m n-1))(hg:∀i,0≤ g i):
    spectralCAS m (gapSpectrum b g)↔alpha m*(∑i,g i)≤ b:=by
  have dp:=physDim_pos hm hmn
  constructor
  · intro h
    have p:=h (firstIndex _ dp) (finalIndex _ dp)
    rw [gapSpectrum_first, gapSpectrum_last,add_sub_cancel_left] at p
    exact p
  · intro h r s
    have lo:b≤ gapSpectrum b g s:=by
      unfold gapSpectrum
      have z:0≤∑i,if s.val< gapIndex i then g i else 0:=sum_nonneg fun i _=> by split <;> simp_all
      linarith
    have hi:gapSpectrum b g r≤ b+∑i,g i:=by
      unfold gapSpectrum
      have z:(∑i,if r.val< gapIndex i then g i else 0)≤∑i,g i:=sum_le_sum fun i _=> by split <;> simp_all
      linarith
    have e:gapSpectrum b g r-gapSpectrum b g s≤∑i,g i:=by linarith
    exact ((mul_le_mul_of_nonneg_left e (alpha_pos hm).le).trans h).trans lo

theorem orderedCAS_preimage{m n:ℕ}(hm:2≤ m)(hmn:m≤ n):
    orderedChart m n ⁻¹' orderedCAS m n=casSet m n:=by
  ext z
  change orderedFull (orderedChart m n z)∧spectralCAS m (completeSpectrum (orderedChart m n z)) ↔
    z∈simplex _∧alpha m*(∑i,zGaps m n z i)≤ zMin m n z
  rw [chart_ordered_iff hm hmn,complete_chart hm hmn]
  constructor
  · rintro ⟨hz,h⟩
    exact ⟨hz,(CAS_gap_iff hm hmn _ _ (zGaps_nonneg hz.1)).1 h⟩
  · rintro ⟨hz,h⟩
    exact ⟨hz,(CAS_gap_iff hm hmn _ _ (zGaps_nonneg hz.1)).2 h⟩

def orderedVolAS(m n:ℕ):ℝ:=volume.real (orderedAS m n)/volume.real (orderedRegion m n)
def orderedVolAPPT(m n:ℕ):ℝ:=volume.real (orderedAPPT m n)/volume.real (orderedRegion m n)
def orderedVolCAS(m n:ℕ):ℝ:=volume.real (orderedCAS m n)/volume.real (orderedRegion m n)

theorem literal_ordered_volumes{m n:ℕ}(hm:2≤ m)(hmn:m≤ n):
    volAS m n=orderedVolAS m n ∧ volAPPT m n=orderedVolAPPT m n ∧ volCAS m n=orderedVolCAS m n:=by
  have a:=chart_ratio hm hmn (orderedAS m n) (orderedRegion m n)
  rw [orderedAS_preimage hm hmn,orderedRegion_preimage hm hmn] at a
  have p:=chart_ratio hm hmn (orderedAPPT m n) (orderedRegion m n)
  rw [orderedAPPT_preimage hm hmn,orderedRegion_preimage hm hmn] at p
  have c:=chart_ratio hm hmn (orderedCAS m n) (orderedRegion m n)
  rw [orderedCAS_preimage hm hmn,orderedRegion_preimage hm hmn] at c
  exact ⟨a,p,c⟩

/-- Exact answer to the asymptotic branch of Tran's spectral-volume question,
in the literal first-D−1 eigenvalue chart of the Euclidean simplex. -/
theorem literal_ordered_volume_limits{m:ℕ}(hm:2≤ m):
    Tendsto (fun n:ℕ=> orderedVolAS m n/orderedVolCAS m n) atTop (𝓝 (limitConstant m)) ∧
    Tendsto (fun n:ℕ=> orderedVolAPPT m n/orderedVolCAS m n) atTop (𝓝 (limitConstant m)) ∧
    Tendsto (fun n:ℕ=> orderedVolAS m n/orderedVolAPPT m n) atTop (𝓝 (1:ℝ)):=by
  obtain ⟨a,b,c⟩:=exact_AS_APPT_CAS_volume_limits hm
  refine ⟨a.congr' ?_,b.congr' ?_,c.congr' ?_⟩ <;>
    filter_upwards [eventually_ge_atTop m] with n hn <;>
    obtain ⟨aa,bb,cc⟩:=literal_ordered_volumes hm hn <;>
    simp only [aa,bb,cc]

#print axioms affine_preimage_volume
#print axioms literal_ordered_volumes
#print axioms literal_ordered_volume_limits
end
end AbsoluteVolume
