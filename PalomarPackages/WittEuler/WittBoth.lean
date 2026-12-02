module
public import WittRight
public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.RingTheory.Noetherian.Basic
@[expose] public section

universe wittFieldU

namespace WittEuler
open MulOpposite
noncomputable section
variable {K : Type*} [Field K]
local notation "A" => WittEuler.U K
local notation "W" => WittEuler.Witt K
local notation "iota" => UniversalEnvelopingAlgebra.ι K (L := W)
local instance : LieRing A := LieRing.ofAssociativeRing
local instance : LieRing Aᵐᵒᵖ := LieRing.ofAssociativeRing
local instance : LieRing Aᵐᵒᵖᵐᵒᵖ := LieRing.ofAssociativeRing

private def antiLie : W →ₗ⁅K⁆ Aᵐᵒᵖ where
  toFun x := op (-iota x)
  map_add' x y := by simp [add_comm]
  map_smul' c x := by simp
  map_lie' {x y} := by
    apply unop_injective
    simp [LieRing.of_associative_ring_bracket, LieHom.map_lie]

private def anti : A →ₐ[K] Aᵐᵒᵖ :=
  UniversalEnvelopingAlgebra.lift K antiLie

private theorem anti_iota (x : W) : anti (iota x) = op (-iota x) := by
  rw [anti, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

private theorem anti_twice (x : A) : unop (anti (unop (anti x))) = x := by
  have he : (AlgHom.op anti).comp anti = (AlgEquiv.opOp K A).toAlgHom := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro y
    change op (anti (unop (anti (iota y)))) = op (op (iota y))
    rw [anti_iota, unop_op, map_neg, anti_iota]
    simp
  have h := DFunLike.congr_fun he x
  exact congrArg (fun y => unop (unop y)) h

private theorem anti_central (x : degZero K) :
    unop (anti (x : A)) ∈ degZero K := by
  change unop (anti (x : A)) ∈ Subalgebra.centralizer K {iota (e0 K)}
  rw [Subalgebra.mem_centralizer_iff]
  intro y hy
  obtain rfl : y = iota (e0 K) := Set.mem_singleton_iff.mp hy
  have hx : (x:A) ∈ Subalgebra.centralizer K {iota (e0 K)} := x.2
  have h := (Subalgebra.mem_centralizer_iff _).1 hx (iota (e0 K)) (by simp)
  change iota (e0 K) * (x : A) = (x : A) * iota (e0 K) at h
  have h' := congrArg (fun z : A => unop (anti z)) h
  simp only [map_mul, unop_mul, anti_iota, unop_op, mul_neg, neg_mul, neg_inj] at h'
  exact h'.symm

private def antiSub (x : degZero K) : degZero K :=
  ⟨unop (anti (x : A)), anti_central x⟩

private def antiRing : degZero K →+* (degZero K)ᵐᵒᵖ where
  toFun x := op (antiSub x)
  map_one' := by
    apply MulOpposite.unop_injective
    apply Subtype.ext
    change unop (anti (1:A)) = 1
    simp
  map_zero' := by
    apply MulOpposite.unop_injective
    apply Subtype.ext
    change unop (anti (0:A)) = 0
    simp
  map_add' x y := by
    apply MulOpposite.unop_injective
    apply Subtype.ext
    change unop (anti ((x:A)+(y:A))) = unop (anti (x:A))+unop (anti (y:A))
    simp
  map_mul' x y := by
    apply MulOpposite.unop_injective
    apply Subtype.ext
    change unop (anti ((x:A)*(y:A))) = unop (anti (y:A))*unop (anti (x:A))
    simp

private theorem antiRing_surjective : Function.Surjective (antiRing (K:=K)) := by
  intro x
  refine ⟨antiSub (unop x), ?_⟩
  apply MulOpposite.unop_injective
  apply Subtype.ext
  exact anti_twice ((unop x : degZero K) : A)

theorem not_left_noetherian (K : Type wittFieldU) [kField : Field K] [kCharZero : CharZero K] :
    ¬ IsNoetherianRing (degZero K) := by
  intro h
  exact not_right_noetherian K
    (isNoetherianRing_of_surjective _ _ (antiRing (K:=K)) antiRing_surjective)

#print axioms not_left_noetherian
end
end WittEuler
