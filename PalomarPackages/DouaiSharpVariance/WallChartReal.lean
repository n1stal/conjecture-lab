module
public import WallChartEquiv

@[expose] public section


namespace DouaiBarycentric
open DouaiStellar DouaiStar DouaiSharp MeasureTheory Set ENNReal Finset Matrix Classical
variable {k:Nat}

noncomputable def wallLinR (w:Finset (L k)) (hw:w.card=k+1) :
    (Fin (k+1)→ℝ)→ₗ[ℝ] RV (Dim k) where
  toFun c:=∑ j:Fin (k+1),c j • castVec (wallIndex w hw j).val
  map_add' c d:=by simp [add_smul,sum_add_distrib]
  map_smul' a c:=by
    change (∑ j:Fin (k+1),(a*c j) • castVec (wallIndex w hw j).val)
      =a • ∑ j:Fin (k+1),c j • castVec (wallIndex w hw j).val
    rw [smul_sum]
    exact sum_congr rfl (fun j _=>(smul_smul a (c j) _).symm)

theorem wallLinR_cast (w:Finset (L k)) (hw:w.card=k+1) (c:Fin (k+1)→ℤ) :
    wallLinR w hw (fun j=>(c j:ℝ))=castVec (wallLin w hw c) := by
  ext i
  change (∑ j:Fin (k+1), (c j:ℝ) • castVec (wallIndex w hw j).val) i =
    ((∑ j:Fin (k+1),c j • (wallIndex w hw j).val) i:ℝ)
  simp [Finset.sum_apply,castVec,smul_eq_mul]

theorem wallLinR_rep (w:Finset (L k)) (hw:w.card=k+1) (c:L k→ℝ) :
    wallLinR w hw (fun j=>c (wallIndex w hw j).val)=rep w c := by
  ext i
  change (∑ j:Fin (k+1),c (wallIndex w hw j).val • castVec (wallIndex w hw j).val) i=_
  rw [Finset.sum_apply]
  change (∑ j:Fin (k+1),c (wallIndex w hw j).val*((wallIndex w hw j).val i:ℝ))=_
  unfold rep
  rw [←sum_attach w (fun r=>c r*(r i:ℝ))]
  exact (wallIndex w hw).sum_comp (fun r=>c r.val*(r.val i:ℝ))

/-- Every nonnegative vector of wall coordinates gives a genuine
point of the wall cone. -/
theorem wallLinR_inCone (w:Finset (L k)) (hw:w.card=k+1)
    (c:Fin (k+1)→ℝ) (hc:∀ j,0≤c j) : wallLinR w hw c∈coneS w := by
  let d:L k→ℝ:=fun r=>if h:r∈w then c ((wallIndex w hw).symm ⟨r,h⟩) else 0
  have hd:∀ r∈w,0≤d r:=by intro r hr;simp [d,hr,hc]
  refine ⟨d,hd,?_⟩
  rw [←wallLinR_rep w hw d]
  congr 1
  funext j
  simp [d,(wallIndex w hw j).property]

/-- Real coordinate map is exactly the real extension of the integral
unimodular change of wall basis. -/
noncomputable def wallChartReal (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hray:∀ r,F.ray r=r) {w:Finset (L k)} (N:WallNeighbors F w)
    (hw:w.card=k+1) {u z:L k}
    (hu:NormalProfile P (insert N.left w) u)
    (hz:NormalProfile P (insert N.right w) z) (hne:u≠z) (C:RidgeChart u z) :
    (Fin (k+1)→ℝ)≃ₗ[ℝ] ℝ×(Fin k→ℝ) :=
  (realExtendEquiv (wallChartEquiv P F hray N hw hu hz hne C)).trans (headEquiv ℝ k)

theorem wallChartReal_preserving (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hray:∀ r,F.ray r=r) {w:Finset (L k)} (N:WallNeighbors F w)
    (hw:w.card=k+1) {u z:L k}
    (hu:NormalProfile P (insert N.left w) u)
    (hz:NormalProfile P (insert N.right w) z) (hne:u≠z) (C:RidgeChart u z) :
    MeasurePreserving (wallChartReal P F hray N hw hu hz hne C) volume volume :=
  (headPreserving k).comp (realExtend_preserving _)

theorem wallChartReal_apply (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hray:∀ r,F.ray r=r) {w:Finset (L k)} (N:WallNeighbors F w)
    (hw:w.card=k+1) {u z:L k}
    (hu:NormalProfile P (insert N.left w) u)
    (hz:NormalProfile P (insert N.right w) z) (hne:u≠z) (C:RidgeChart u z)
    (c:Fin (k+1)→ℝ) :
    wallChartReal P F hray N hw hu hz hne C c=ridgeProject ℝ k (C.real (wallLinR w hw c)) := by
  let f: (Fin (k+1)→ℝ)→ₗ[ℝ] ℝ×(Fin k→ℝ):=(wallChartReal P F hray N hw hu hz hne C).toLinearMap
  let g: (Fin (k+1)→ℝ)→ₗ[ℝ] ℝ×(Fin k→ℝ):=(ridgeProject ℝ k).comp (C.real.toLinearMap.comp (wallLinR w hw))
  have he:f=g:=by
    apply real_map_ext_lattice
    intro d
    change headEquiv ℝ k (realExtendEquiv (wallChartEquiv P F hray N hw hu hz hne C)
      (fun i=>(d i:ℝ)))=ridgeProject ℝ k (C.real (wallLinR w hw (fun i=>(d i:ℝ))))
    rw [wallLinR_cast,C.compat]
    have hh:realExtendEquiv (wallChartEquiv P F hray N hw hu hz hne C) (fun i=>(d i:ℝ))=
        fun i=>((wallChartEquiv P F hray N hw hu hz hne C d i:ℤ):ℝ) := realExtend_cast _ _
    rw [hh]
    have hcast:∀ x:Fin (k+1)→ℤ,headEquiv ℝ k (fun i=>(x i:ℝ))=
      (((headEquiv ℤ k x).1 : ℝ),fun i=>((headEquiv ℤ k x).2 i : ℝ)) := by intro x;rfl
    rw [hcast,wallChartEquiv_apply]
    rfl
  exact congrArg (fun h:(Fin (k+1)→ℝ)→ₗ[ℝ] ℝ×(Fin k→ℝ)=>h c) he

theorem wallChartReal_second_zero (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hray:∀ r,F.ray r=r) {w:Finset (L k)} (N:WallNeighbors F w)
    (hw:w.card=k+1) {u z:L k}
    (hu:NormalProfile P (insert N.left w) u)
    (hz:NormalProfile P (insert N.right w) z) (hne:u≠z) (C:RidgeChart u z)
    (c:Fin (k+1)→ℝ) : (C.real (wallLinR w hw c)).2.1=0 := by
  let f:(Fin (k+1)→ℝ)→ₗ[ℝ] ℝ:=(LinearMap.fst ℝ ℝ (Fin k→ℝ)).comp
    ((LinearMap.snd ℝ ℝ (ℝ×(Fin k→ℝ))).comp (C.real.toLinearMap.comp (wallLinR w hw)))
  have he:f=0:=by
    apply real_map_ext_lattice
    intro d
    change (C.real (wallLinR w hw (fun i=>(d i:ℝ)))).2.1=0
    rw [wallLinR_cast,C.compat]
    change ((C.integral (wallLin w hw d)).2.1:ℝ)=0
    rw [chart_second_wall P F hray N hw hu hz hne C d]
    norm_num
  exact congrArg (fun h:(Fin (k+1)→ℝ)→ₗ[ℝ] ℝ=>h c) he

theorem wallChartReal_first (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hray:∀ r,F.ray r=r) {w:Finset (L k)} (N:WallNeighbors F w)
    (hw:w.card=k+1) {u z:L k}
    (hu:NormalProfile P (insert N.left w) u)
    (hz:NormalProfile P (insert N.right w) z) (hne:u≠z) (C:RidgeChart u z)
    (c:Fin (k+1)→ℝ) :
    (wallChartReal P F hray N hw hu hz hne C c).1=
      ∑ j:Fin (k+1),(P.heightZ (wallIndex w hw j).val:ℝ)*c j := by
  rw [wallChartReal_apply]
  change (C.real (wallLinR w hw c)).1=_
  rw [C.first_real]
  change scalar (castVec u) (∑ j:Fin (k+1),c j • castVec (wallIndex w hw j).val)=_
  change scalarMap (castVec u) _=_
  rw [map_sum]
  apply sum_congr rfl
  intro j _
  change scalar (castVec u) (c j • castVec (wallIndex w hw j).val)=_
  rw [scalar_smul,←cast_dotI,←hu.2 _ (mem_insert_of_mem (wallIndex w hw j).property)]
  ring

#print axioms wallChartReal_apply
#print axioms wallChartReal_second_zero
end DouaiBarycentric


