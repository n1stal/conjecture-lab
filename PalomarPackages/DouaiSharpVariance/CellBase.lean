module
public import WallPyramid

@[expose] public section


namespace DouaiBarycentric
open DouaiStellar DouaiStar DouaiSharp MeasureTheory Set ENNReal Finset Matrix Classical
open scoped Pointwise
variable {k:Nat}

theorem weightedSimplex_compact {n:ℕ} (b:Fin n→ℝ) (hb:∀ i,0<b i) :
    IsCompact (WeightedSimplex b) := by
  have hc:IsClosed (WeightedSimplex b) := by
    have he:WeightedSimplex b=(⋂ i:Fin n,{x:Fin n→ℝ|0≤x i})∩{x|∑ i,b i*x i≤1} := by ext x;simp [WeightedSimplex]
    rw [he]
    exact (isClosed_iInter (fun i=>isClosed_le continuous_const (continuous_apply i))).inter
      (isClosed_le (continuous_finsetSum _ (fun i _=>continuous_const.mul (continuous_apply i))) continuous_const)
  let B:Set (Fin n→ℝ):=Set.univ.pi fun i=>Set.Icc (0:ℝ) (b i)⁻¹
  have hB:IsCompact B:=isCompact_univ_pi fun _=>isCompact_Icc
  apply hB.of_isClosed_subset hc
  intro x hx
  refine Set.mem_pi.mpr (fun i _=>⟨hx.1 i,?_⟩)
  have hs:b i*x i≤∑ j,b j*x j := single_le_sum (fun j _=>mul_nonneg (hb j).le (hx.1 j)) (mem_univ i)
  have hh:b i*x i≤1:=le_trans hs hx.2
  rw [←one_div]
  exact (le_div_iff₀ (hb i)).mpr (by simpa [mul_comm] using hh)

theorem ridgeCell_finite (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hray:∀ r,F.ray r=r) {w:Finset (L k)} (N:WallNeighbors F w)
    (hw:w.card=k+1) {u z:L k}
    (hu:NormalProfile P (insert N.left w) u)
    (hz:NormalProfile P (insert N.right w) z) (hne:u≠z) (C:RidgeChart u z) :
    volume (ridgeCell C w)≠⊤ := by
  have hP:IsCompact (wallPyramid C w) := by
    rw [wallPyramid_eq_image P F hray N hw hu hz hne C]
    exact (weightedSimplex_compact _ (wallHeights_pos P F hray N hw)).image
      (wallChartReal P F hray N hw hu hz hne C).continuous_of_finiteDimensional
  have hcompact:IsCompact (Prod.snd '' wallPyramid C w):=hP.image continuous_snd
  have hsub:ridgeCell C w⊆Prod.snd '' wallPyramid C w := by
    intro z hz
    exact ⟨(1,z),⟨⟨zero_le_one,le_rfl⟩,hz⟩,rfl⟩
  exact ne_of_lt (lt_of_le_of_lt (measure_mono hsub) hcompact.measure_lt_top)

theorem cone_smul_pos {w:Finset (L k)} {x:RV (Dim k)} (hx:x∈coneS w)
    {t:ℝ} (ht:0≤t) : t • x∈coneS w := by
  obtain ⟨c,hc⟩:=hx
  refine ⟨fun v=>t*c v,fun v hv=>mul_nonneg ht (hc.1 v hv),?_⟩
  ext i
  unfold rep
  rw [Pi.smul_apply,smul_eq_mul,←hc.2]
  change (∑ v∈w,t*c v*(v i:ℝ))=t*(∑ v∈w,c v*(v i:ℝ))
  rw [mul_sum]
  exact sum_congr rfl (fun v _=>by ring)

theorem cone_height_zero (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hray:∀ r,F.ray r=r) {w:Finset (L k)} (N:WallNeighbors F w)
    {u:L k} (hu:NormalProfile P (insert N.left w) u) {x:RV (Dim k)}
    (hx:x∈coneS w) (hzero:scalar (castVec u) x=0) : x=0 := by
  obtain ⟨c,hc⟩:=hx
  have hpos:∀ r∈w,0<scalar (castVec u) (castVec r) := by
    intro r hr
    rw [←cast_dotI,←hu.2 r (mem_insert_of_mem hr)]
    exact_mod_cast heightZ_mem_pos P F hray N.left_present (mem_insert_of_mem hr)
  have hsum:=hzero
  rw [←hc.2,scalar_rep] at hsum
  have hc0:∀ r∈w,c r=0 := by
    intro r hr
    have hle:c r*scalar (castVec u) (castVec r)≤∑ v∈w,c v*scalar (castVec u) (castVec v):=
      single_le_sum (fun v hv=>mul_nonneg (hc.1 v hv) (hpos v hv).le) hr
    rw [hsum] at hle
    have hh:=le_antisymm hle (mul_nonneg (hc.1 r hr) (hpos r hr).le)
    exact (mul_eq_zero.mp hh).resolve_right (ne_of_gt (hpos r hr))
  rw [←hc.2]
  ext i
  unfold rep
  exact sum_eq_zero (fun v hv=>by rw [hc0 v hv,zero_mul])

theorem ridgeCell_nonempty (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hray:∀ r,F.ray r=r) {w:Finset (L k)} (N:WallNeighbors F w) (hw:w.card=k+1)
    {u z:L k} (hu:NormalProfile P (insert N.left w) u)
    (hz:NormalProfile P (insert N.right w) z) (hne:u≠z) (C:RidgeChart u z) :
    (ridgeCell C w).Nonempty := by
  let c:Fin (k+1)→ℝ:=fun j=>if j=0 then (wallHeights P w hw j)⁻¹ else 0
  have hc:∀ j,0≤c j := by
    intro j;unfold c;split
    · exact inv_nonneg.mpr (wallHeights_pos P F hray N hw _).le
    · norm_num
  let x:=wallLinR w hw c
  have hcone:x∈coneS w:=wallLinR_inCone w hw c hc
  have hzero: (C.real x).2.1=0:=wallChartReal_second_zero P F hray N hw hu hz hne C c
  have hfirst:(C.real x).1=1 := by
    have hh:=wallChartReal_first P F hray N hw hu hz hne C c
    rw [wallChartReal_apply] at hh
    change (C.real x).1=∑ j,wallHeights P w hw j*c j at hh
    rw [hh]
    have he:∀ j:Fin (k+1),wallHeights P w hw j*c j=(if j=0 then 1 else 0) := by
      intro j;unfold c
      split
      · exact mul_inv_cancel₀ (wallHeights_pos P F hray N hw j).ne'
      · simp
    simp [he]
  let p:Fin k→ℝ:=(C.real x).2.2
  refine ⟨p,?_⟩
  change C.real.symm (1,0,p)∈coneS w
  have he:C.real x=(1,0,p):=Prod.ext hfirst (Prod.ext hzero rfl)
  rw [←he,C.real.symm_apply_apply]
  exact hcone

#print axioms ridgeCell_finite
#print axioms ridgeCell_nonempty
end DouaiBarycentric


