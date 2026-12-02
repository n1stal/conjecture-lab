module
public import FiniteQuotient
public import Mathlib.LinearAlgebra.Pi
@[expose] public section
namespace DeterminantalKneser
open Finset Submodule Module
noncomputable section
set_option linter.unusedSectionVars false
universe u
variable {ι M:Type*} {G:Type u} [Fintype ι] [DecidableEq ι] [AddCommGroup M] [AddCommGroup G]

/-- Any nonzero point in a quotient of a finite free integral module can be
separated from zero by a homomorphism to a finite cyclic group. -/
theorem surj_cyclic_separate (b:Module.Basis ι ℤ M)
    (F:M→ₗ[ℤ] G)(hF:Function.Surjective F)(g:G)(hg:g≠0):
    ∃ m:ℕ,0<m ∧ ∃ f:G→+ZMod m,f g≠0:=by
  obtain ⟨x,hx⟩:=hF g
  have hx':x∉LinearMap.ker F:=by
    intro h
    exact hg (hx ▸ LinearMap.mem_ker.mp h)
  obtain ⟨m,hm,f,hker,hfx⟩:=lattice_separate b (LinearMap.ker F) x hx'
  let f' := ((LinearMap.ker F).liftQ f hker).comp (F.quotKerEquivOfSurjective hF).symm.toLinearMap
  refine ⟨m,hm,f'.toAddMonoidHom,?_⟩
  rw [←hx]
  change f' (F x)≠0
  unfold f'
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearMap.quotKerEquivOfSurjective_symm_apply,Submodule.liftQ_apply]
  exact hfx

/-- Simultaneously separate all distinct points of a finite subset by a
finite abelian quotient. Surjectivity is not needed for the final map. -/
theorem finite_separation (b:Module.Basis ι ℤ M)
    (F:M→ₗ[ℤ] G)(hF:Function.Surjective F)(S:Finset G):
    ∃ (H:Type u) (_:AddCommGroup H) (_:Fintype H) (f:G→+H), Set.InjOn f (S:Set G):=by
  classical
  let P:Type u := {p:(↑S:Set G)×(↑S:Set G) // p.1≠p.2}
  have hsep:∀p:P,∃ m:ℕ,0<m ∧ ∃ f:G→+ZMod m,(f p.val.1.val)≠(f p.val.2.val):=by
    intro p
    obtain ⟨m,hm,f,hf⟩:=surj_cyclic_separate b F hF (p.val.1.val-p.val.2.val)
      (sub_ne_zero.mpr (fun h=>p.property (Subtype.ext h)))
    refine ⟨m,hm,f,?_⟩
    rw [map_sub,sub_ne_zero] at hf
    exact hf
  choose m hm f hf using hsep
  let := fun p:P=>NeZero.of_pos (hm p)
  let H:=∀p:P,ZMod (m p)
  let h:G→+H:={toFun:=fun g p=>f p g,map_zero':=by ext p;exact map_zero _,map_add':=by intro x y;ext p;exact map_add _ _ _}
  refine ⟨H,inferInstance,inferInstance,h,?_⟩
  intro x hx y hy heq
  by_contra hne
  let p:P:=⟨(⟨x,hx⟩,⟨y,hy⟩),fun h=>hne (congrArg Subtype.val h)⟩
  exact hf p (congrFun (show h x=h y from heq) p)

#print axioms finite_separation
end
end DeterminantalKneser
