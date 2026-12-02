module
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
@[expose] public section
namespace PureMulti
open Module Submodule LinearMap Set Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {F U W:Type*} [Field F] [AddCommGroup U] [Module F U] [Module.Finite F U]
variable [AddCommGroup W] [Module F W] [Module.Finite F W]

def vanishMap (C:Submodule F (U→ₗ[F]W))(V:Submodule F U):C→ₗ[F](V→ₗ[F]W) where
  toFun a:=a.val.comp V.subtype
  map_add' a b:=by ext x;rfl
  map_smul' t a:=by ext x;rfl

def vanishSpace (C:Submodule F (U→ₗ[F]W))(V:Submodule F U):Submodule F C := (vanishMap C V).ker

theorem vanish_ker_le (C:Submodule F (U→ₗ[F]W))(V:Submodule F U)(a:vanishSpace C V):
    V≤a.val.val.ker :=by
  intro u hu
  have h:a.val.val.comp V.subtype=0:=a.property
  exact congrFun (congrArg DFunLike.coe h) ⟨u,hu⟩

theorem vanish_finrank_lower (C:Submodule F (U→ₗ[F]W))(V:Submodule F U) :
    finrank F C ≤ finrank F V * finrank F W + finrank F (vanishSpace C V) := by
  have h:=LinearMap.finrank_range_add_finrank_ker (vanishMap C V)
  have hle:=Submodule.finrank_le (vanishMap C V).range
  rw [Module.finrank_linearMap] at hle
  unfold vanishSpace
  omega

theorem vanish_nonzero_data (C:Submodule F (U→ₗ[F]W))(V:Submodule F U)(W0:Submodule F W)
    (d:ℕ)(hUV:finrank F U=finrank F V+d)
    (hmin:∀ A∈C,A≠0→d≤finrank F A.range)
    (hexc:∀ A∈C,A≠0→finrank F A.range=d→A.range=W0)
    (a:vanishSpace C V)(ha:a.val.val≠0):
    a.val.val.ker=V ∧ a.val.val.range=W0 := by
  have hle:=vanish_ker_le C V a
  have hk:=Submodule.finrank_mono hle
  have hr:=LinearMap.finrank_range_add_finrank_ker a.val.val
  have hlow:=hmin _ a.val.property ha
  have hrank:finrank F a.val.val.range=d:=by omega
  have hker:finrank F a.val.val.ker=finrank F V:=by omega
  exact ⟨(Submodule.eq_of_le_of_finrank_eq hle hker.symm).symm,hexc _ a.val.property ha hrank⟩

theorem vanish_image_le (C:Submodule F (U→ₗ[F]W))(V:Submodule F U)(W0:Submodule F W)
    (d:ℕ)(hUV:finrank F U=finrank F V+d)
    (hmin:∀ A∈C,A≠0→d≤finrank F A.range)
    (hexc:∀ A∈C,A≠0→finrank F A.range=d→A.range=W0)
    (a:vanishSpace C V): a.val.val.range≤W0 :=by
  by_cases h:a.val.val=0
  · rw [h,LinearMap.range_zero];exact bot_le
  · rw [(vanish_nonzero_data C V W0 d hUV hmin hexc a h).2]

theorem score_unique (C:Submodule F (U→ₗ[F]W))(W0:Submodule F W)(d:ℕ)
    (hW:finrank F W0=d)(hmin:∀ A∈C,A≠0→d≤finrank F A.range)
    (w:W→ₗ[F]F)(hw:∃ a∈W0,w a≠0)
    {A B:U→ₗ[F]W}(hA:A∈C)(hB:B∈C)(hAW:A.range≤W0)(hBW:B.range≤W0)
    (hscore:w.comp A=w.comp B): A=B :=by
  by_contra hne
  have hD:A-B∈C:=C.sub_mem hA hB
  have hD0:A-B≠0:=sub_ne_zero.mpr hne
  have hR:(A-B).range≤W0:=by
    rintro y ⟨x,rfl⟩
    exact W0.sub_mem (hAW ⟨x,rfl⟩) (hBW ⟨x,rfl⟩)
  have hEq:(A-B).range=W0:=Submodule.eq_of_le_of_finrank_le hR (by rw [hW];exact hmin _ hD hD0)
  obtain ⟨a,ha,hwa⟩:=hw
  have hAR:a∈(A-B).range:=hEq.symm ▸ ha
  obtain ⟨x,hx⟩:=hAR
  apply hwa
  rw [←hx,LinearMap.sub_apply,map_sub]
  exact sub_eq_zero.mpr (congrFun (congrArg DFunLike.coe hscore) x)

def scoreMap (C:Submodule F (U→ₗ[F]W))(V:Submodule F U)(w:W→ₗ[F]F):
    vanishSpace C V→ₗ[F]V.dualAnnihilator :=
  ((LinearMap.compRight F w).comp (C.subtype.comp (vanishSpace C V).subtype)).codRestrict V.dualAnnihilator (by
    intro a
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro u hu
    have h:=vanish_ker_le C V a hu
    change w (a.val.val u)=0
    rw [show a.val.val u=0 from h,map_zero])

theorem scoreMap_surj (C:Submodule F (U→ₗ[F]W))(V:Submodule F U)(W0:Submodule F W)
    (d:ℕ)(hUV:finrank F U=finrank F V+d)(hW:finrank F W0=d)
    (hDim:d≤finrank F (vanishSpace C V))
    (hmin:∀ A∈C,A≠0→d≤finrank F A.range)
    (hexc:∀ A∈C,A≠0→finrank F A.range=d→A.range=W0)
    (w:W→ₗ[F]F)(hw:∃ a∈W0,w a≠0): Function.Surjective (scoreMap C V w) :=by
  have hinj:Function.Injective (scoreMap C V w):=by
    intro a b h
    have hh:w.comp a.val.val=w.comp b.val.val:=congrArg Subtype.val h
    have hE:=score_unique C W0 d hW hmin w hw a.val.property b.val.property
      (vanish_image_le C V W0 d hUV hmin hexc a) (vanish_image_le C V W0 d hUV hmin hexc b) hh
    exact Subtype.ext (Subtype.ext hE)
  have hAnn:=Subspace.finrank_add_finrank_dualAnnihilator_eq V
  have hAnn':finrank F V.dualAnnihilator=d:=by omega
  have hr:=LinearMap.finrank_range_of_inj hinj
  apply LinearMap.range_eq_top.mp
  have hle:=Submodule.finrank_le (scoreMap C V w).range
  exact Submodule.eq_top_of_finrank_eq (K:=F) (V:=↥V.dualAnnihilator) (S:=(scoreMap C V w).range) (by omega)

#print axioms scoreMap_surj
end
end PureMulti
