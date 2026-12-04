module
public import NLFTCutGeometry
public import NLFTWienerCoeff
public import NLFTHalfProject

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators Topology
open Filter Set
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

/-- Actual matrix inversion at the native cutoff. -/
theorem rightCut_inv_mul (F:FourierL2) (n:ℤ) (J:ℕ) (h:n.natAbs≤J) :
    rightCut F n J=
      pairMul .compact (pairInv (leftCut F n J)) (bilateralPair F J) := by
  rw [bilateral_cut F n J h,←pairMul_assoc,pairInv_left .compact _ (leftCut_det F n J),
    one_pairMul]

theorem rightCut_a_identity (F:FourierL2) (n:ℤ) (J:ℕ) (h:n.natAbs≤J) :
    (rightCut F n J).a=
      reflect (leftCut F n J).a*(bilateralPair F J).a+
      (leftCut F n J).b*reflect (bilateralPair F J).b := by
  rw [rightCut_inv_mul F n J h]
  simp [pairInv,pairMul]

theorem rightCut_b_identity (F:FourierL2) (n:ℤ) (J:ℕ) (h:n.natAbs≤J) :
    (rightCut F n J).b=
      reflect (leftCut F n J).a*(bilateralPair F J).b-
      (leftCut F n J).b*reflect (bilateralPair F J).a := by
  rw [rightCut_inv_mul F n J h]
  simp [pairInv,pairMul,sub_eq_add_neg]

theorem rightCut_w_a_identity (F:FourierL2) (n:ℤ) (J:ℕ) (h:n.natAbs≤J) :
    wEmb (rightCut F n J).a=
      wreflect (wEmb (leftCut F n J).a)*wEmb (bilateralPair F J).a+
      wEmb (leftCut F n J).b*wreflect (wEmb (bilateralPair F J).b) := by
  rw [rightCut_a_identity F n J h]
  simp [map_add,map_mul]

theorem rightCut_w_b_identity (F:FourierL2) (n:ℤ) (J:ℕ) (h:n.natAbs≤J) :
    wEmb (rightCut F n J).b=
      wreflect (wEmb (leftCut F n J).a)*wEmb (bilateralPair F J).b-
      wEmb (leftCut F n J).b*wreflect (wEmb (bilateralPair F J).a) := by
  rw [rightCut_b_identity F n J h]
  simp [map_sub,map_mul]

theorem leftCut_wa_support (F:FourierL2) (n:ℤ) (J:ℕ) :
    WSupport (wEmb (leftCut F n J).a) (fun k=>k≤0) :=
  (wSupport_emb _ _).mpr (leftCut_a_support F n J)
theorem rightCut_wa_support (F:FourierL2) (n:ℤ) (J:ℕ) :
    WSupport (wEmb (rightCut F n J).a) (fun k=>k≤0) :=
  (wSupport_emb _ _).mpr (rightCut_a_support F n J)
theorem leftCut_wb_support (F:FourierL2) (n:ℤ) (J:ℕ) (h:n.natAbs≤J) :
    WSupport (wEmb (leftCut F n J).b) (fun k=>k≤n) :=
  (wSupport_emb _ _).mpr (leftCut_b_support F n J h)
theorem rightCut_wb_support (F:FourierL2) (n:ℤ) (J:ℕ) :
    WSupport (wEmb (rightCut F n J).b) (fun k=>n<k) :=
  (wSupport_emb _ _).mpr (rightCut_b_support F n J)

/-- Nonnegative projection of the right diagonal is its exact constant,
not a symbol-dependent normalization. -/
theorem rightCut_a_nonneg_projection (F:FourierL2) (n:ℤ) (J:ℕ) :
    wproject (fun k=>0≤k) (wEmb (rightCut F n J).a)=
      wscalar (rightNormalizer F n J:ℂ) := by
  apply wcoef_ext
  intro k
  rw [wcoef_project,wcoef_emb,wcoef_wscalar]
  by_cases hz:k=0
  · subst k
    simp [rightCut_a_const]
  · have hz':(0:ℤ)≠k:=Ne.symm hz
    by_cases hk:0≤k
    · rw [ite_eq_left hk,ite_eq_right hz']
      exact coef_zero_of_support (rightCut_a_support F n J) (by omega)
    · simp [hk,hz']

/-- The product of the actual right off-diagonal and a nonnegative-frequency
Wiener function has zero projection onto all indices at or left of n. -/
theorem rightCut_b_mul_project_zero (F:FourierL2) (n:ℤ) (J:ℕ) (v:Wiener)
    (hv:WSupport v (fun k=>0≤k)) :
    wproject (fun k=>k≤n) (wEmb (rightCut F n J).b*v)=0 := by
  have h:WSupport (wEmb (rightCut F n J).b*v) (fun k=>n<k):=
    wSupport_mul (rightCut_wb_support F n J) hv (fun i j hi hj=>by omega)
  apply wcoef_ext
  intro k
  rw [wcoef_project,wcoef_zero]
  by_cases hk:k≤n
  · rw [ite_eq_left hk]
    exact h k (by omega)
  · rw [ite_eq_right hk]

theorem leftCut_b_project (F:FourierL2) (n:ℤ) (J:ℕ) (h:n.natAbs≤J) :
    wproject (fun k=>k≤n) (wEmb (leftCut F n J).b)=wEmb (leftCut F n J).b :=
  wproject_eq_self (leftCut_wb_support F n J h)

theorem leftCut_reflect_a_project_nonneg (F:FourierL2) (n:ℤ) (J:ℕ) :
    wproject (fun k=>0≤k) (wreflect (wEmb (leftCut F n J).a))=
      wreflect (wEmb (leftCut F n J).a) := by
  apply wproject_eq_self
  exact wSupport_weaken (wSupport_reflect (leftCut_wa_support F n J)) (fun k hk=>by omega)

theorem rightCut_reflect_a_project_nonneg (F:FourierL2) (n:ℤ) (J:ℕ) :
    wproject (fun k=>0≤k) (wreflect (wEmb (rightCut F n J).a))=
      wreflect (wEmb (rightCut F n J).a) := by
  apply wproject_eq_self
  exact wSupport_weaken (wSupport_reflect (rightCut_wa_support F n J)) (fun k hk=>by omega)

/-- All four literal circle functions of a compact unit-determinant pair
are uniformly bounded by one, including the genuine reflected functions. -/
theorem compact_pair_circle_bounds (p:LoopPair) (h:pairDet .compact p=1) :
    CircleBound p.a 1 ∧ CircleBound p.b 1 ∧
      CircleBound (reflect p.a) 1 ∧ CircleBound (reflect p.b) 1 := by
  have ha:CircleBound p.a 1:=by
    intro z hz
    have hh:=eval_compact_norm p z hz h
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    nlinarith [sq_nonneg ‖evalL p.b z (norm_one_ne_zero hz)‖]
  have hb:CircleBound p.b 1:=by
    intro z hz
    have hh:=eval_compact_norm p z hz h
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    nlinarith [sq_nonneg ‖evalL p.a z (norm_one_ne_zero hz)‖]
  exact ⟨ha,hb,circle_reflect ha,circle_reflect hb⟩

theorem leftCut_circle_bounds (F:FourierL2) (n:ℤ) (J:ℕ) :
    CircleBound (leftCut F n J).a 1 ∧ CircleBound (leftCut F n J).b 1 ∧
      CircleBound (reflect (leftCut F n J).a) 1 ∧
      CircleBound (reflect (leftCut F n J).b) 1 :=
  compact_pair_circle_bounds _ (leftCut_det F n J)
theorem rightCut_circle_bounds (F:FourierL2) (n:ℤ) (J:ℕ) :
    CircleBound (rightCut F n J).a 1 ∧ CircleBound (rightCut F n J).b 1 ∧
      CircleBound (reflect (rightCut F n J).a) 1 ∧
      CircleBound (reflect (rightCut F n J).b) 1 :=
  compact_pair_circle_bounds _ (rightCut_det F n J)
theorem bilateral_circle_bounds (F:FourierL2) (J:ℕ) :
    CircleBound (bilateralPair F J).a 1 ∧ CircleBound (bilateralPair F J).b 1 ∧
      CircleBound (reflect (bilateralPair F J).a) 1 ∧
      CircleBound (reflect (bilateralPair F J).b) 1 :=
  compact_pair_circle_bounds _ (bilateral_det F J)

#print axioms rightCut_inv_mul
#print axioms rightCut_w_a_identity
#print axioms rightCut_w_b_identity
#print axioms rightCut_a_nonneg_projection
#print axioms rightCut_b_mul_project_zero
#print axioms compact_pair_circle_bounds
end BaxterNLFT
end
