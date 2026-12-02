module
public import ActualPolytope

@[expose] public section


namespace DouaiBarycentric
open DouaiStellar DouaiStar DouaiSharp MeasureTheory Set ENNReal Finset Matrix Classical
variable {k:Nat}

def polarBody (P:ReflexiveHV (Dim k)) : Set (RV (Dim k)) :=
  {y|∀ x∈polyBody P,scalar y x≤1}

theorem scalar_comm (x y:RV (Dim k)) : scalar x y=scalar y x := by
  unfold scalar
  exact sum_congr rfl (fun i _=>mul_comm _ _)

theorem scalar_left_add (x y z:RV (Dim k)) : scalar (x+y) z=scalar x z+scalar y z := by
  unfold scalar
  simp [add_mul,sum_add_distrib]

theorem scalar_left_smul (a:ℝ) (x y:RV (Dim k)) : scalar (a • x) y=a*scalar x y := by
  rw [scalar_comm,scalar_smul,scalar_comm y x]

/-- Polar of the exact finite H/V lattice model is the conventional
convex hull of the integral normal vectors. Thus the model genuinely
describes reflexive lattice polytopes. -/
theorem polarBody_convexHull (P:ReflexiveHV (Dim k)) :
    polarBody P=convexHull ℝ ((P.normals.image castVec:Set (RV (Dim k)))) := by
  let A:Finset (RV (Dim k)):=P.normals.image castVec
  have hcompact:IsCompact (convexHull ℝ (A:Set (RV (Dim k)))):=A.finite_toSet.isCompact_convexHull ℝ
  ext y
  constructor
  · intro hy
    by_contra hn
    obtain ⟨f,t,hf,ht⟩:=geometric_hahn_banach_closed_point
      (convex_convexHull ℝ (A:Set (RV (Dim k)))) hcompact.isClosed hn
    let x:RV (Dim k):=fun i=>f (Pi.single i 1)
    have he:∀ z:RV (Dim k),f z=scalar z x := by
      have hh:f.toLinearMap=scalarMap x := by
        apply (Pi.basisFun ℝ (Dim k)).ext
        intro i
        rw [Pi.basisFun_apply]
        change f (Pi.single i 1)=∑ j,x j*(Pi.single i (1:ℝ):RV (Dim k)) j
        rw [Finset.sum_eq_single i]
        · simp [x]
        · intro j _ hji
          rw [Pi.single_eq_of_ne hji]
          simp
        · simp
      intro z
      have h:=congrArg (fun g:RV (Dim k)→ₗ[ℝ] ℝ=>g z) hh
      change f z=scalar x z at h
      rw [scalar_comm] at h
      exact h
    have hx:x≠0 := by
      intro h
      obtain ⟨u,hu⟩:=P.normals_nonempty
      have ha:castVec u∈convexHull ℝ (A:Set (RV (Dim k))) :=
        subset_convexHull ℝ _ (mem_image.mpr ⟨u,hu,rfl⟩)
      have hh:=hf (castVec u) ha
      rw [he,h] at hh ht
      simp [scalar] at hh ht
      linarith
    obtain ⟨u,hu,hpos⟩:=P.positive_normal hx
    obtain ⟨v,hv,hmax⟩:=exists_max_image P.normals (fun u=>scalar (castVec u) x) P.normals_nonempty
    let M:=scalar (castVec v) x
    have hM:0<M:=lt_of_lt_of_le hpos (hmax _ hu)
    have hxP:M⁻¹ • x∈polyBody P := by
      intro w hw
      rw [scalar_smul,←div_eq_inv_mul]
      exact (div_le_iff₀ hM).mpr (by simpa using hmax w hw)
    have hvA:castVec v∈convexHull ℝ (A:Set (RV (Dim k))) :=
      subset_convexHull ℝ _ (mem_image.mpr ⟨v,hv,rfl⟩)
    have hm:=hf (castVec v) hvA
    rw [he] at hm ht
    have hlt:M<scalar y x:=lt_trans hm ht
    have hbound:=hy (M⁻¹ • x) hxP
    rw [scalar_smul,←div_eq_inv_mul] at hbound
    have hh:scalar y x≤M:=by simpa using (div_le_iff₀ hM).mp hbound
    exact (not_lt_of_ge hh) hlt
  · intro hy x hx
    have hh:y∈convexHull ℝ (A:Set (RV (Dim k))):=hy
    obtain ⟨c,hcn,hcs,hrep⟩:=Finset.mem_convexHull'.mp hh
    rw [←hrep]
    have he:scalar (∑ a∈A,c a • a) x=∑ a∈A,c a*scalar a x := by
      rw [scalar_comm]
      change scalarMap x _=_
      rw [map_sum]
      apply sum_congr rfl
      intro a _
      change scalar x (c a • a)=_
      rw [scalar_smul,scalar_comm x a]
    rw [he,←hcs]
    apply sum_le_sum
    intro a ha
    have hax:scalar a x≤1 := by
      obtain ⟨u,hu,rfl⟩:=mem_image.mp ha
      exact hx u hu
    simpa using mul_le_mul_of_nonneg_left hax (hcn a ha)

#print axioms polarBody_convexHull
end DouaiBarycentric

