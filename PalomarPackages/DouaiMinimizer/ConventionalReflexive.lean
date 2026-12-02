module
public import PolarActual

@[expose] public section


namespace DouaiBarycentric
open DouaiStellar DouaiStar MeasureTheory Set Finset Matrix Classical
variable {k:ℕ}

/-- Conversely, every conventional reflexive polytope specified by its
finite primal and polar integral hulls admits the H/V data used in the
variance theorem. No half-space representation is presumed. -/
noncomputable def conventionalReflexive (V A:Finset (L k))
    (h0:(0:RV (Dim k))∈interior (convexHull ℝ (V.image castVec:Set (RV (Dim k)))))
    (hpolar:{y:RV (Dim k)|∀ x∈convexHull ℝ (V.image castVec:Set (RV (Dim k))),scalar y x≤1}=
        convexHull ℝ (A.image castVec:Set (RV (Dim k)))) : ReflexiveHV (Dim k) where
  vertices:=V
  normals:=A
  normals_nonempty:=by
    by_contra! hn
    have hz:(0:RV (Dim k))∈{y:RV (Dim k)|∀ x∈convexHull ℝ (V.image castVec:Set (RV (Dim k))),scalar y x≤1}:=by
      intro x _
      simp [scalar]
    rw [hpolar,hn] at hz
    simp at hz
  vertex_bound:=by
    intro u hu v hv
    have hh:castVec u∈convexHull ℝ (A.image castVec:Set (RV (Dim k))) :=
      subset_convexHull ℝ _ (mem_image.mpr ⟨u,hu,rfl⟩)
    rw [←hpolar] at hh
    exact hh (castVec v) (subset_convexHull ℝ _ (mem_image.mpr ⟨v,hv,rfl⟩))
  hv:=by
    intro x hx
    let K:=convexHull ℝ (V.image castVec:Set (RV (Dim k)))
    have hc:IsCompact K:=(V.image castVec).finite_toSet.isCompact_convexHull ℝ
    have hmem:x∈K := by
      by_contra hn
      obtain ⟨f,t,hf,ht⟩:=geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hc.isClosed hn
      have htpos:0<t:=by simpa using hf 0 (interior_subset h0)
      let y:RV (Dim k):=fun i=>f (Pi.single i 1)
      have he:∀ z:RV (Dim k),f z=scalar y z := by
        have hh:f.toLinearMap=scalarMap y := by
          apply (Pi.basisFun ℝ (Dim k)).ext
          intro i
          rw [Pi.basisFun_apply]
          change f (Pi.single i 1)=∑ j,y j*(Pi.single i (1:ℝ):RV (Dim k)) j
          rw [Finset.sum_eq_single i]
          · simp [y]
          · intro j _ hji
            rw [Pi.single_eq_of_ne hji]
            simp
          · simp
        intro z
        exact congrArg (fun g:RV (Dim k)→ₗ[ℝ] ℝ=>g z) hh
      have hy:t⁻¹ • y∈{y:RV (Dim k)|∀ x∈K,scalar y x≤1}:=by
        intro z hz
        rw [scalar_left_smul,←div_eq_inv_mul,←he]
        exact (div_le_iff₀ htpos).mpr (by simpa using (hf z hz).le)
      have hy':t⁻¹ • y∈convexHull ℝ (A.image castVec:Set (RV (Dim k))) := by
        rw [←hpolar]
        exact hy
      obtain ⟨d,hd,hs,hr⟩:=Finset.mem_convexHull'.mp hy'
      have hrep:scalar (t⁻¹ • y) x≤1 := by
        rw [←hr]
        have he':scalar (∑ a∈A.image castVec,d a • a) x=
              ∑ a∈A.image castVec,d a*scalar a x := by
          rw [scalar_comm]
          change scalarMap x _=_
          rw [map_sum]
          apply sum_congr rfl
          intro a _
          change scalar x (d a • a)=_
          rw [scalar_smul,scalar_comm x a]
        rw [he',←hs]
        apply sum_le_sum
        intro a ha
        obtain ⟨u,hu,rfl⟩:=mem_image.mp ha
        simpa using mul_le_mul_of_nonneg_left (hx u hu) (hd _ ha)
      rw [scalar_left_smul,←div_eq_inv_mul,←he] at hrep
      have hh:f x≤t := by simpa using (div_le_iff₀ htpos).mp hrep
      exact (not_lt_of_ge hh) ht
    obtain ⟨d,hd,hs,hr⟩:=Finset.mem_convexHull'.mp hmem
    let c:L k→ℝ:=fun v=>d (castVec v)
    have hcn:∀ v∈V,0≤c v := fun v hv=>hd _ (mem_image.mpr ⟨v,hv,rfl⟩)
    have hcs:∑ v∈V,c v=1 := by
      rw [sum_image (fun _ _ _ _ he=>castVec_inj he)] at hs
      exact hs
    have he:rep V c=x := by
      rw [sum_image (fun _ _ _ _ he=>castVec_inj he)] at hr
      ext i
      have hh:=congrFun hr i
      rw [Finset.sum_apply] at hh
      exact hh
    exact ⟨c,⟨hcn,he⟩,hcs⟩

#print axioms conventionalReflexive
end DouaiBarycentric
