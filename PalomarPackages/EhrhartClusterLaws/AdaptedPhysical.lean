module
public import SplitRealVolume
@[expose] public section
open Set Matrix Module Finset MeasureTheory
namespace EhrhartCluster
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {M:Submodule ℤ (ι→ℤ)}{r:ℕ}
variable (s:Basis.SmithNormalForm M ι r)
noncomputable def adaptMap:(ι→ℝ)→ₗ[ℝ]((Fin r→ℝ)×(freeIndex s→ℝ)) where
  toFun x:=baseDilation s (splitReal s (realBasisChart s.bM x))
  map_add' x y:=by
    simp only [map_add,splitReal_apply,baseDilation_apply,Pi.add_apply,Prod.mk_add_mk,mul_add];rfl
  map_smul' c x:=by
    simp only [map_smul,splitReal_apply,baseDilation_apply,Pi.smul_apply,Prod.smul_mk,smul_eq_mul,RingHom.id_apply]
    apply Prod.ext
    · funext j
      change ((s.a j).natAbs:ℝ)*(c*_)=c*(_*_)
      ring
    · rfl
theorem adapt_bijective:Function.Bijective (adaptMap s):=by
  change Function.Bijective ((baseDilation s) ∘ (splitReal s) ∘ (realBasisChart s.bM))
  apply Function.Bijective.comp _ ((splitReal s).bijective.comp (realBasisChart s.bM).bijective)
  have dn(j:Fin r):((s.a j).natAbs:ℝ)≠0:=by exact_mod_cast Int.natAbs_ne_zero.mpr (smith_coeff_ne_zero s j)
  constructor
  · intro p q eq
    simp only [baseDilation_apply,Prod.mk.injEq] at eq
    exact Prod.ext (funext fun j=>mul_left_cancel₀ (dn j) (congrFun eq.1 j)) eq.2
  · intro y
    refine ⟨(fun j=>y.1 j/(s.a j).natAbs,y.2),?_⟩
    rw [baseDilation_apply]
    apply Prod.ext
    · funext j
      change _*(y.1 j/_)=y.1 j
      rw [mul_comm,div_mul_cancel₀ _ (dn j)]
    · rfl
noncomputable def adaptEquiv:(ι→ℝ)≃ₗ[ℝ]((Fin r→ℝ)×(freeIndex s→ℝ)):=LinearEquiv.ofBijective (adaptMap s) (adapt_bijective s)
theorem adapt_apply (x:ι→ℝ):
    adaptEquiv s x=(fun j=>((s.a j).natAbs:ℝ)*(realBasisChart s.bM x) (s.f j),fun j=>(realBasisChart s.bM x) j.val):=by
  change baseDilation s (splitReal s _)=_
  rw [splitReal_apply,baseDilation_apply]
theorem adapt_volume (C:Set (ι→ℝ)):
    volume.real (adaptEquiv s '' C)=(Nat.card (baseLayers s):ℝ)*volume.real C:=by
  change volume.real ((fun x=>baseDilation s (splitReal s (realBasisChart s.bM x))) '' C)=_
  have e:((fun x=>baseDilation s (splitReal s (realBasisChart s.bM x))) '' C)=(baseDilation s '' (splitReal s '' (realBasisChart s.bM '' C))):=by simp only [Set.image_image]
  rw [e,baseDilation_volume,splitReal_volume,real_basis_volume]
theorem adapt_lattice_base (x:ι→ℝ)(hx:reduceTor x∈annihilator M):∃b:Fin r→ℤ,zcast b=(adaptEquiv s x).1:=by
  rw [adapt_apply]
  choose b hb using base_phys_integral s x hx
  exact ⟨b,funext hb⟩
#print axioms adapt_volume
#print axioms adapt_lattice_base
end EhrhartCluster
