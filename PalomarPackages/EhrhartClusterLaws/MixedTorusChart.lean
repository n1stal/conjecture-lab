module
public import SmithLayerCoordinates
@[expose] public section
set_option linter.unusedSimpArgs false
open Set Module
namespace EhrhartCluster
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {N:Submodule ℤ (ι→ℤ)}{r:ℕ}
def torLayer (a:ℤ):AddSubgroup UnitAddCircle where
  carrier:={x|a • x=0}
  zero_mem':=smul_zero _
  add_mem':=fun {x y} hx hy=>by change a • (x+y)=0;rw [smul_add,hx,hy,zero_add]
  neg_mem':=fun {x} hx=>by change a • (-x)=0;rw [smul_neg,hx,neg_zero]
theorem finite_torLayer (a:ℤ)(ha:a≠0):Finite (torLayer a):=by
  have H:=AddCircle.finite_torsion (1:ℝ) (Int.natAbs_pos.mpr ha)
  apply (H.subset ?_).to_subtype
  intro x hx
  exact natAbs_nsmul_eq_zero.mpr hx
variable (s:Basis.SmithNormalForm N ι r)
abbrev baseLayers:=∀j:Fin r,torLayer (s.a j)
abbrev freeIndex:=(range s.f)ᶜ
noncomputable instance baseLayersFinite:Finite (baseLayers s):=by
  have h(j:Fin r):Finite (torLayer (s.a j)):=finite_torLayer _ (smith_coeff_ne_zero s j)
  exact Pi.finite
noncomputable def fillCoords (y:baseLayers s × UnitAddTorus (freeIndex s)):UnitAddTorus ι:=
  fun i=>if h:∃j,s.f j=i then (y.1 h.choose).val else y.2 ⟨i,h⟩
omit [Fintype ι] in
theorem fill_at (y:baseLayers s × UnitAddTorus (freeIndex s))(j:Fin r):
    fillCoords s y (s.f j)=(y.1 j).val:=by
  classical
  have h:∃k,s.f k=s.f j:=⟨j,rfl⟩
  simp only [fillCoords,dite_eq_left h,s.f.injective h.choose_spec]
  exact congrArg (fun l:Fin r=>(y.1 l).val) (s.f.injective h.choose_spec)
omit [Fintype ι] in
theorem fill_free (y:baseLayers s × UnitAddTorus (freeIndex s))(j:freeIndex s):
    fillCoords s y j.val=y.2 j:=by
  classical
  exact dite_eq_right j.property
noncomputable def mixedEquiv:
    (baseLayers s × UnitAddTorus (freeIndex s)) ≃+ annihilator N where
  toFun y:=⟨(torBasisEquiv s.bM).symm (fillCoords s y),by
    rw [ann_basis_criterion s,(torBasisEquiv s.bM).apply_symm_apply]
    intro j
    rw [fill_at]
    exact (y.1 j).property⟩
  invFun x:=(fun j=>⟨(torBasisEquiv s.bM x.val) (s.f j),((ann_basis_criterion s x.val).mp x.property) j⟩,
    fun j=>(torBasisEquiv s.bM x.val) j.val)
  left_inv y:=by
    ext1
    · funext j
      apply Subtype.ext
      change ((torBasisEquiv s.bM) ((torBasisEquiv s.bM).symm _)) _=_
      rw [(torBasisEquiv s.bM).apply_symm_apply,fill_at]
    · ext1 j
      change ((torBasisEquiv s.bM) ((torBasisEquiv s.bM).symm _)) _=_
      rw [(torBasisEquiv s.bM).apply_symm_apply,fill_free]
  right_inv x:=by
    apply Subtype.ext
    apply (torBasisEquiv s.bM).injective
    rw [(torBasisEquiv s.bM).apply_symm_apply]
    ext1 i
    by_cases h:∃j,s.f j=i
    · obtain ⟨j,rfl⟩:=h;rw [fill_at]
    · rw [show i=(⟨i,h⟩:freeIndex s).val from rfl,fill_free]
  map_add' x y:=by
    apply Subtype.ext
    change (torBasisEquiv s.bM).symm (fillCoords s (x+y))=(torBasisEquiv s.bM).symm (fillCoords s x)+(torBasisEquiv s.bM).symm (fillCoords s y)
    rw [←map_add]
    congr 1
    ext1 i
    by_cases h:∃j,s.f j=i
    · obtain ⟨j,rfl⟩:=h;simp [fill_at]
    · simp [fillCoords,h]
omit [Fintype ι] in
theorem fill_continuous:Continuous (fillCoords s):=by
  classical
  apply continuous_pi
  intro i
  by_cases h:∃j,s.f j=i
  · simp only [fillCoords,dite_eq_left h];fun_prop
  · simp only [fillCoords,dite_eq_right h];fun_prop
theorem mixed_continuous:Continuous (mixedEquiv s):=by
  apply Continuous.subtype_mk
  exact (torBasisInverseContinuous s.bM).comp (fill_continuous s)
#print axioms mixedEquiv
end EhrhartCluster
