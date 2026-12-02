module
public import AdaptedPhysical
public import TiledConvergence
@[expose] public section
open Set Matrix Module Finset MeasureTheory
namespace EhrhartCluster
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {M:Submodule ℤ (ι→ℤ)}{r:ℕ}
variable (s:Basis.SmithNormalForm M ι r)
noncomputable def baseClass (a:Fin r→ℤ):baseLayers s:=fun j=>⟨((a j:ℝ)/(s.a j).natAbs:ℝ),by
  apply (tor_layer_real_iff _ _).mpr
  exact ⟨a j,by have hn:((s.a j).natAbs:ℝ)≠0:=by exact_mod_cast Int.natAbs_ne_zero.mpr (smith_coeff_ne_zero s j)
                rw [mul_comm,div_mul_cancel₀ _ hn]⟩⟩
theorem adapt_reduce (a:Fin r→ℤ)(v:freeIndex s→ℝ):
    reduceTor ((adaptEquiv s).symm (zcast a,v))=embedMixed s (baseClass s a,reduceTor v):=by
  let x:=(adaptEquiv s).symm (zcast a,v)
  have ex:adaptEquiv s x=(zcast a,v):=(adaptEquiv s).apply_symm_apply _
  rw [adapt_apply] at ex
  have E:(torBasisEquiv s.bM) (reduceTor x)=reduceTor (realBasisChart s.bM x):=(real_basis_reduce s.bM x).symm
  apply (torBasisEquiv s.bM).injective
  change (torBasisEquiv s.bM) (reduceTor x)=(torBasisEquiv s.bM) ((torBasisEquiv s.bM).symm _)
  rw [E,(torBasisEquiv _).apply_symm_apply]
  ext1 i
  by_cases h:∃j,s.f j=i
  · obtain ⟨j,rfl⟩:=h
    rw [fill_at]
    have eq:((s.a j).natAbs:ℝ)*realBasisChart s.bM x (s.f j)=(a j:ℝ):=congrFun (congrArg Prod.fst ex) j
    have dn:((s.a j).natAbs:ℝ)≠0:=by exact_mod_cast Int.natAbs_ne_zero.mpr (smith_coeff_ne_zero s j)
    exact congrArg (fun w:ℝ=>(w:UnitAddCircle)) ((eq_div_iff dn).mpr (by rwa [mul_comm]))
  · let j:freeIndex s:=⟨i,h⟩
    rw [show i=j.val from rfl,fill_free]
    exact congrArg (fun w:ℝ=>(w:UnitAddCircle)) (congrFun (congrArg Prod.snd ex) j)
theorem reduce_cubeLift {J:Type*} [Fintype J](t:J→ℝ)(g:UnitAddTorus J):reduceTor (cubeLift t g)=g:=
  funext fun _=>AddCircle.coe_equivIoc
theorem cubeLift_inside {J:Type*} [Fintype J](t:J→ℝ)(g:UnitAddTorus J):cubeLift t g∈boxIoc t:=fun j=>
  (AddCircle.equivIoc 1 (t j) (g j)).property
#print axioms adapt_reduce
end EhrhartCluster
