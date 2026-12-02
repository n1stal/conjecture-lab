module
public import ExactTorusCount
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
@[expose] public section
open Matrix Module Set
namespace EhrhartCluster
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
def castPoint (z:ι→ℤ):ι→ℝ:=fun i=>(z i:ℝ)
omit [DecidableEq ι] in
theorem cast_mulVec (A:Matrix ι ι ℤ)(v:ι→ℤ):castPoint (A *ᵥ v)=(A.map Int.cast)*ᵥcastPoint v:=
  funext fun i=>(Int.castRingHom ℝ).map_mulVec A v i
noncomputable def realMatrixEquiv (A:Matrix ι ι ℤ)(hn:A.det≠0):(ι→ℝ)≃ₗ[ℝ](ι→ℝ):=by
  let R:=A.map (Int.cast:ℤ→ℝ)
  have dn:R.det≠0:=by
    have e:R.det=(A.det:ℝ):=((Int.castRingHom ℝ).map_det A).symm
    rw [e];exact_mod_cast hn
  have inj:Function.Injective R.toLin':=mulVec_injective_of_det_ne_zero dn
  exact LinearEquiv.ofBijective R.toLin' ⟨inj,LinearMap.surjective_of_injective inj⟩
theorem realMatrix_apply (A:Matrix ι ι ℤ)(hn:A.det≠0)(x:ι→ℝ):
    realMatrixEquiv A hn x=(A.map Int.cast)*ᵥx:=rfl
noncomputable def torQuotient (A:Matrix ι ι ℤ)(hn:A.det≠0):(ι→ℤ)→+annihilator (rowLattice A) where
  toFun z:=⟨reduceTor ((realMatrixEquiv A hn).symm (castPoint z)),by
    apply (inverse_lattice_mem A _).mpr
    exact ⟨z,(realMatrixEquiv A hn).apply_symm_apply _⟩⟩
  map_zero':=by
    apply Subtype.ext
    change reduceTor ((realMatrixEquiv A hn).symm (castPoint 0))=0
    rw [show (castPoint (0:ι→ℤ))=0 by ext i;simp [castPoint],map_zero]
    rfl
  map_add' x y:=by
    apply Subtype.ext
    have e:castPoint (x+y)=castPoint x+castPoint y:=by ext i;simp [castPoint]
    change reduceTor ((realMatrixEquiv A hn).symm (castPoint (x+y)))=_
    rw [e,map_add]
    exact funext fun i=>AddCircle.coe_add _ _ _
theorem torQuotient_surj (A:Matrix ι ι ℤ)(hn:A.det≠0):Function.Surjective (torQuotient A hn):=by
  intro t
  let y:ι→ℝ:=fun i=>(AddCircle.equivIoc 1 0 (t.val i)).val
  have ey:reduceTor y=t.val:=funext fun i=>AddCircle.coe_equivIoc
  have hy:reduceTor y∈annihilator (rowLattice A):=ey ▸ t.property
  obtain ⟨z,hz⟩:=(inverse_lattice_mem A y).mp hy
  have h:(realMatrixEquiv A hn).symm (castPoint z)=y:=(realMatrixEquiv A hn).symm_apply_eq.mpr hz.symm
  exact ⟨z,Subtype.ext (show reduceTor ((realMatrixEquiv A hn).symm (castPoint z))=t.val by rw [h,ey])⟩
theorem torQuotient_ker (A:Matrix ι ι ℤ)(hn:A.det≠0):
    (torQuotient A hn).ker=A.toLin'.range.toAddSubgroup:=by
  ext z
  let y:=(realMatrixEquiv A hn).symm (castPoint z)
  have hy:realMatrixEquiv A hn y=castPoint z:=(realMatrixEquiv A hn).apply_symm_apply _
  constructor
  · intro h
    have H:reduceTor y=0:=congrArg Subtype.val (show torQuotient A hn z=0 from h)
    have hZ(i:ι):∃k:ℤ,(k:ℝ)=y i:=by
      have hh:(y i:UnitAddCircle)=0:=congrFun H i
      simpa only [AddCircle.coe_eq_zero_iff,zsmul_eq_mul,mul_one] using hh
    choose v hv using hZ
    have E:castPoint (A *ᵥ v)=castPoint z:=by
      rw [cast_mulVec,←realMatrix_apply A hn,show castPoint v=y from funext hv,hy]
    refine ⟨v,funext fun i=>?_⟩
    exact_mod_cast (show ((A *ᵥ v) i:ℝ)=(z i:ℝ) from congrFun E i)
  · rintro ⟨v,rfl⟩
    apply Subtype.ext
    change reduceTor ((realMatrixEquiv A hn).symm (castPoint (A *ᵥ v)))=0
    rw [cast_mulVec,←realMatrix_apply A hn,LinearEquiv.symm_apply_apply]
    ext1 i
    change ((v i:ℝ):UnitAddCircle)=0
    rw [AddCircle.coe_eq_zero_iff];exact ⟨v i,by simp⟩
/-- The order of the physical torus subgroup is exactly the normalized
fundamental volume of the chosen integer simplex. -/
theorem torus_card_det (A:Matrix ι ι ℤ)(hn:A.det≠0):Nat.card (annihilator (rowLattice A))=A.det.natAbs:=by
  let e:=LinearEquiv.ofInjective A.toLin' (mulVec_injective_of_det_ne_zero hn)
  have D:=A.toLin'.range.natAbs_det_equiv e
  have H:(A.toLin'.range.subtype ∘ₗ AddMonoidHom.toIntLinearMap (e: (ι→ℤ) →+ A.toLin'.range))=A.toLin':=rfl
  rw [H,LinearMap.det_toLin'] at D
  let q:=torQuotient A hn
  calc
    Nat.card (annihilator (rowLattice A))=Nat.card ((ι→ℤ) ⧸ q.ker):=
      (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective q (torQuotient_surj A hn)).toEquiv).symm
    _=A.det.natAbs:=by rw [show q.ker=A.toLin'.range.toAddSubgroup from torQuotient_ker A hn];exact D.symm
#print axioms torus_card_det
end EhrhartCluster
