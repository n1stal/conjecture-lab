module
public import ActualDilation
public import Mathlib.Analysis.Convex.Combination

@[expose] public section


namespace DouaiBarycentric
open DouaiStellar DouaiStar DouaiSharp MeasureTheory Set ENNReal Finset Matrix Classical Polynomial
variable {k:Nat}

theorem castVec_inj : Function.Injective (castVec (D:=Dim k)) := by
  intro x y h
  ext i
  have he:=congrFun h i
  change (x i:ℝ)=(y i:ℝ) at he
  exact_mod_cast he

/-- The finite H/V specification denotes exactly the conventional
real convex hull of its finite integer vertices. -/
theorem polyBody_convexHull (P:ReflexiveHV (Dim k)) :
    polyBody P=convexHull ℝ ((P.vertices.image castVec:Set (RV (Dim k)))) := by
  ext x
  rw [Finset.mem_convexHull']
  constructor
  · intro hx
    obtain ⟨c,hc,hs⟩:=P.hv x hx
    let d:RV (Dim k)→ℝ:=fun y=>if h:∃ v:L k,castVec v=y then c (Classical.choose h) else 0
    have hd:∀ v:L k,d (castVec v)=c v := by
      intro v
      unfold d
      have h:∃ w:L k,castVec w=castVec v:=⟨v,rfl⟩
      rw [dite_eq_left h]
      exact congrArg c (castVec_inj (Classical.choose_spec h))
    refine ⟨d,?_,?_,?_⟩
    · intro y hy
      obtain ⟨v,hv,rfl⟩:=mem_image.mp hy
      rw [hd]
      exact hc.1 v hv
    · rw [sum_image (fun _ _ _ _ he=>castVec_inj he)]
      simp_rw [hd]
      exact hs
    · rw [sum_image (fun _ _ _ _ he=>castVec_inj he)]
      simp_rw [hd]
      ext i
      rw [Finset.sum_apply]
      exact congrFun hc.2 i
  · rintro ⟨d,hd,hsum,he⟩ u hu
    let c:L k→ℝ:=fun v=>d (castVec v)
    have hcn:∀ v∈P.vertices,0≤c v := fun v hv=>hd _ (mem_image.mpr ⟨v,hv,rfl⟩)
    have hcs:∑ v∈P.vertices,c v=1 := by
      rw [sum_image (fun _ _ _ _ he=>castVec_inj he)] at hsum
      exact hsum
    have hc:rep P.vertices c=x := by
      rw [sum_image (fun _ _ _ _ he=>castVec_inj he)] at he
      ext i
      have hh:=congrFun he i
      rw [Finset.sum_apply] at hh
      exact hh
    rw [←hc,scalar_rep,←hcs]
    apply sum_le_sum
    intro v hv
    simpa using mul_le_mul_of_nonneg_left (P.vertex_bound u hu v hv) (hcn v hv)

theorem interior_strict_normals (P:ReflexiveHV (Dim k)) (x:RV (Dim k))
    (hx:x∈interior (polyBody P)) :
    ∀ u∈P.normals,scalar (castVec u) x<1 := by
  intro u hu
  have hle:scalar (castVec u) x≤1:=interior_subset hx u hu
  by_contra! hn
  have he:scalar (castVec u) x=1:=le_antisymm hle hn
  have hne:u≠0 := by
    intro h
    rw [h] at he
    simp [scalar,castVec] at he
  have hpos:0<scalar (castVec u) (castVec u) := by
    unfold scalar castVec
    have hi:∃ i:Dim k,u i≠0 := by
      by_contra! h
      exact hne (funext h)
    obtain ⟨i,hi⟩:=hi
    have hpos:0<(u i:ℝ)*(u i:ℝ):=mul_self_pos.mpr (by exact_mod_cast hi)
    exact lt_of_lt_of_le hpos (single_le_sum (fun j _=>mul_self_nonneg (u j:ℝ)) (mem_univ i))
  let f:ℝ→RV (Dim k):=fun t=>x+t • castVec u
  have hf:Continuous f:=continuous_const.add (continuous_id.smul continuous_const)
  have hopen:IsOpen (f⁻¹'interior (polyBody P)):=isOpen_interior.preimage hf
  have hzero:(0:ℝ)∈f⁻¹'interior (polyBody P):=by simpa [f] using hx
  obtain ⟨δ,hδ,hball⟩:=Metric.isOpen_iff.mp hopen 0 hzero
  let t:=δ/2
  have ht:0<t:=by dsimp [t];linarith
  have hbt:t∈Metric.ball 0 δ := by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht];dsimp [t];linarith
  have hmem:f t∈polyBody P:=interior_subset (hball hbt)
  have hh:=hmem u hu
  change scalar (castVec u) (x+t • castVec u)≤1 at hh
  rw [scalar_add,scalar_smul,he] at hh
  linarith [mul_pos ht hpos]

theorem interior_lattice_unique (P:ReflexiveHV (Dim k)) (x:L k)
    (hx:castVec x∈interior (polyBody P)):x=0 :=
  strict_interior_lattice P x (interior_strict_normals P _ hx)

#print axioms polyBody_convexHull
#print axioms interior_lattice_unique
end DouaiBarycentric

