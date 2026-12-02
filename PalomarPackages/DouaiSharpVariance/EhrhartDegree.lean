module
public import WeightedVarianceIdentity

@[expose] public section


namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Polynomial Classical
variable {D:Type*} [Fintype D] [DecidableEq D]

theorem rayDen_coeff_top (P:ReflexiveHV D) (G:MatrixFan D) (r:↥(allRays G)) :
    (rayDen P G r).coeff (P.height r.val) = -1 := by
  have hp:=P.ray_height_pos G r
  unfold rayDen
  simp [coeff_one,hp.ne']

theorem rayDen_degree (P:ReflexiveHV D) (G:MatrixFan D) (r:↥(allRays G)) :
    (rayDen P G r).natDegree = P.height r.val := by
  apply le_antisymm
  · unfold rayDen
    exact (natDegree_sub_le _ _).trans (by simp)
  · apply le_natDegree_of_ne_zero
    rw [rayDen_coeff_top]
    norm_num

theorem rayDen_nonzero (P:ReflexiveHV D) (G:MatrixFan D) (r:↥(allRays G)) :
    rayDen P G r≠0 := by
  intro h
  have hh:=rayDen_coeff_top P G r
  rw [h,coeff_zero] at hh
  norm_num at hh

theorem fanDen_degree (P:ReflexiveHV D) (G:MatrixFan D) :
    (fanDen P G).natDegree = ∑ r:↥(allRays G),P.height r.val := by
  unfold fanDen
  rw [natDegree_prod _ _ (fun r _=>rayDen_nonzero P G r)]
  simp_rw [rayDen_degree]

theorem fanDen_nonzero (P:ReflexiveHV D) (G:MatrixFan D) :
    fanDen P G≠0 := by
  unfold fanDen
  exact Finset.prod_ne_zero_iff.mpr (fun r _=>rayDen_nonzero P G r)

theorem fanNum_degree (P:ReflexiveHV D) (G:MatrixFan D) :
    (fanNum P G).natDegree ≤ (fanDen P G).natDegree := by
  unfold fanNum
  rw [fanDen_degree]
  apply natDegree_sum_le_of_forall_le
  intro f _
  refine (natDegree_prod_le _ _).trans ?_
  apply sum_le_sum
  intro r _
  unfold rayNum
  split <;> simp [rayDen_degree]

/-- The count-defined polynomial is genuinely the degree-at-most-d
Ehrhart h-star vector, not a longer artificial coefficient sequence. -/
theorem ehrhartNumerator_degree (P:ReflexiveHV D) {H:ℤ[X]}
    (hH:IsEhrhartNumerator P H) : H.natDegree≤Fintype.card D := by
  obtain ⟨G,hu,hG,heq⟩:=ehrhartNumerator_exists_fan_formula P hH
  by_cases he:H=0
  · simp [he]
  have hh:=congrArg Polynomial.natDegree heq
  rw [natDegree_mul (fanDen_nonzero P G) he] at hh
  have hs:(1-X:ℤ[X]).natDegree=1 := by
    rw [natDegree_sub_eq_right_of_natDegree_lt] <;> simp
  have ht:((1-X:ℤ[X])^(Fintype.card D)).natDegree=Fintype.card D := by
    rw [natDegree_pow,hs,mul_one]
  have hm:=natDegree_mul_le (p:=((1-X:ℤ[X])^(Fintype.card D))) (q:=fanNum P G)
  rw [←hh,ht] at hm
  have hn:=fanNum_degree P G
  omega

theorem ehrhartNumerator_support (P:ReflexiveHV D) {H:ℤ[X]}
    (hH:IsEhrhartNumerator P H) : H.support⊆range (Fintype.card D+1) := by
  intro i hi
  rw [mem_range]
  have hd:=ehrhartNumerator_degree P hH
  have hh:=le_natDegree_of_mem_supp i hi
  omega

theorem ehrhartNumerator_firstMoment {k:ℕ} (P:ReflexiveHV (Dim k))
    {H:ℤ[X]} (hH:IsEhrhartNumerator P H) :
    (∑ i∈H.support,(H.coeff i:ℚ)*(i:ℚ))=(k+2:ℚ)*hMass H/2 := by
  obtain ⟨G,hunit,hG⟩:=P.exists_smooth_radial_refinement
  let F:=smoothMatrixFanToFan G hunit
  have hjet:=ehrhartNumerator_actualFanJet P hH G hG hunit
  have hcoef:=actualFanJet_coeffs P F
  have h0:(Hjet H).coeff 0=actualFanV P F := (hjet 0 (by omega)).trans hcoef.1
  have h1:(Hjet H).coeff 1=-(k+2:ℚ)*actualFanV P F/2 :=
    (hjet 1 (by omega)).trans hcoef.2.1
  have hm:hMass H=actualFanV P F := (Hjet_coeffs H).1.symm.trans h0
  rw [(Hjet_coeffs H).2.1,←hm] at h1
  linarith

theorem hMass_eq_range (P:ReflexiveHV D) {H:ℤ[X]} (hH:IsEhrhartNumerator P H) :
    hMass H=∑ i∈range (Fintype.card D+1),(H.coeff i:ℚ) := by
  unfold hMass
  apply sum_subset (ehrhartNumerator_support P hH)
  intro i _ h
  rw [notMem_support_iff.mp h]
  norm_num

theorem centeredMoment_eq_range (P:ReflexiveHV D) {H:ℤ[X]} (hH:IsEhrhartNumerator P H) :
    centeredSecondMoment H (Fintype.card D)=
    ∑ i∈range (Fintype.card D+1),(H.coeff i:ℚ)*((i:ℚ)-(Fintype.card D:ℚ)/2)^2 := by
  unfold centeredSecondMoment
  apply sum_subset (ehrhartNumerator_support P hH)
  intro i _ h
  rw [notMem_support_iff.mp h]
  simp

#print axioms ehrhartNumerator_degree
#print axioms ehrhartNumerator_firstMoment
#print axioms centeredMoment_eq_range
end DouaiBarycentric
