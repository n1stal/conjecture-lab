module
public import WeightedVarianceIdentity

@[expose] public section


namespace DouaiBarycentric
open DouaiStellar DouaiStar DouaiSharp MeasureTheory Set ENNReal Finset Matrix Classical Polynomial
open scoped Pointwise
variable {k:Nat}

theorem height_zero_iff (P:ReflexiveHV (Dim k)) (x:L k) : P.height x=0↔x=0 := by
  constructor
  · intro h
    by_contra hn
    have hp:=P.heightZ_pos hn
    rw [←P.int_height,h] at hp
    norm_num at hp
  · intro h
    subst x
    unfold ReflexiveHV.height
    rw [P.heightZ_zero]
    norm_num

theorem origin_mem_polyBody (P:ReflexiveHV (Dim k)) : (0:RV (Dim k))∈polyBody P := by
  intro u _
  simp [scalar]

/-- The ordinary k-dilate lattice point count is exactly the
height-defined count, including the k=0 convention. -/
theorem height_le_iff_actual_dilate (P:ReflexiveHV (Dim k)) (x:L k) (m:ℕ) :
    P.height x≤m↔castVec x∈(m:ℝ) • polyBody P := by
  by_cases hm:m=0
  · subst m
    rw [Nat.le_zero, height_zero_iff]
    constructor
    · intro h
      subst x
      exact ⟨0,origin_mem_polyBody P,by ext i;simp [castVec]⟩
    · rintro ⟨y,hy,h⟩
      have he:castVec x=0 := by rw [←h];norm_num
      ext i
      have hh:=congrFun he i
      change (x i:ℝ)=0 at hh
      change x i=0
      exact_mod_cast hh
  · have hp:0<(m:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero hm
    rw [P.height_le_iff]
    constructor
    · intro h
      let y:RV (Dim k):=(m:ℝ)⁻¹ • castVec x
      refine ⟨y,?_,?_⟩
      · intro u hu
        unfold y
        rw [scalar_smul,←cast_dotI,←div_eq_inv_mul]
        exact (div_le_iff₀ hp).mpr (by simpa using (show (dotI u x:ℝ)≤(m:ℝ) from by exact_mod_cast h u hu))
      · simp [y,smul_smul,mul_inv_cancel₀ hp.ne']
    · rintro ⟨y,hy,h⟩ u hu
      have hu' := hy u hu
      have hh:scalar (castVec u) (castVec x)≤(m:ℝ) := by
        rw [←h,scalar_smul]
        simpa using mul_le_mul_of_nonneg_left hu' hp.le
      rw [←cast_dotI] at hh
      exact_mod_cast hh

theorem dilateCount_actual (P:ReflexiveHV (Dim k)) (m:ℕ) :
    P.dilateCount m=Nat.card {x:L k//castVec x∈(m:ℝ) • polyBody P} := by
  unfold ReflexiveHV.dilateCount
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun x=>height_le_iff_actual_dilate P x m))

/-- Integral H-description at height one implies the origin is the
only lattice point satisfying every strict facet inequality. -/
theorem strict_interior_lattice (P:ReflexiveHV (Dim k)) (x:L k)
    (hx:∀ u∈P.normals,scalar (castVec u) (castVec x)<1) : x=0 := by
  by_contra hn
  have hp:=P.heightZ_pos hn
  have hh:P.heightZ x≤0 := by
    apply (P.heightZ_le x).mpr
    intro u hu
    have h:=hx u hu
    rw [←cast_dotI] at h
    have hi:dotI u x<1:=by exact_mod_cast h
    omega
  omega

theorem origin_interior (P:ReflexiveHV (Dim k)) : (0:RV (Dim k))∈interior (polyBody P) := by
  let S:Set (RV (Dim k)):=⋂ u∈P.normals,{x:RV (Dim k)|scalar (castVec u) x<1}
  have hS:IsOpen S:=isOpen_biInter_finset (fun u _=>isOpen_lt (scalar_continuous _) continuous_const)
  have hsub:S⊆polyBody P := by
    intro x hx u hu
    have h:=Set.mem_iInter.mp hx u
    exact ((Set.mem_iInter.mp h hu):scalar (castVec u) x<1).le
  have hzero:(0:RV (Dim k))∈S:=by
    simp [S,scalar]
  exact interior_maximal hsub hS hzero

#print axioms height_le_iff_actual_dilate
#print axioms strict_interior_lattice
#print axioms origin_interior
end DouaiBarycentric

