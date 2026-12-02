module
public import FMPBadSwap
public import FMPEndpointOrder
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
@[expose] public section
namespace FMPShifted
noncomputable section
open Finset Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1000000
variable {n:ℕ}

noncomputable instance (P Q:Point):Fintype (NEPath P Q):=Fintype.ofFinite _

abbrev GoodFamily (src snk:Fin n→Point) := {p:WrappedFamily src snk // ¬HasCollision p}
noncomputable instance (src snk:Fin n→Point):Fintype (GoodFamily src snk):=Fintype.ofFinite _

def pathMatrix (src snk:Fin n→Point):Matrix (Fin n) (Fin n) ℤ :=
  fun i j=>Nat.card (NEPath (src j) (snk i))

theorem determinant_family_sum (src snk:Fin n→Point):
    (pathMatrix src snk).det=∑ p:WrappedFamily src snk,familySign p := by
  classical
  rw [Matrix.det_apply',Fintype.sum_sigma]
  apply sum_congr rfl
  intro σ _
  simp only [pathMatrix,familySign,Nat.card_eq_fintype_card,Finset.sum_const,nsmul_eq_mul,card_univ]
  rw [Fintype.card_pi,Nat.cast_prod]
  exact mul_comm _ _

theorem determinant_noncollision_sum (src snk:Fin n→Point):
    (pathMatrix src snk).det=∑ p:GoodFamily src snk,familySign p.val := by
  classical
  rw [determinant_family_sum]
  have hsplit:=Fintype.sum_subtype_add_sum_subtype (p:=HasCollision (src:=src) (snk:=snk)) familySign
  have hh:(∑ p:BadFamily src snk,familySign p.val)+(∑ p:GoodFamily src snk,familySign p.val)=
      ∑ p:WrappedFamily src snk,familySign p:=by
    convert hsplit using 1 <;> congr <;> apply Subsingleton.elim
  rw [bad_sign_sum,zero_add] at hh
  exact hh.symm

def goodIdentityEquiv (src snk:Fin n→Point)
    (hsx:Antitone (fun i=>(src i).1)) (hsy:StrictMono (fun i=>(src i).2))
    (htx:StrictAnti (fun i=>(snk i).1)) (hty:StrictMono (fun i=>(snk i).2)) :
    GoodFamily src snk ≃ {F:PathFamily src snk (Equiv.refl _) //DisjointPaths src snk F} where
  toFun p:=by
    have hp:=noncollision_identity p.val hsx hsy htx hty p.property
    rcases p with ⟨⟨σ,F⟩,h⟩
    change σ=Equiv.refl _ at hp
    subst σ
    exact ⟨F,h⟩
  invFun F:=⟨⟨Equiv.refl _,F.val⟩,F.property⟩
  left_inv p:=by
    have hp:=noncollision_identity p.val hsx hsy htx hty p.property
    rcases p with ⟨⟨σ,F⟩,h⟩
    change σ=Equiv.refl _ at hp
    subst σ
    rfl
  right_inv F:=rfl

/-- Lindström–Gessel–Viennot for finite north-east paths with ordered
sources and sinks. The determinant counts precisely the nonintersecting
identity-matched lattice path families. -/
theorem lgv_ordered (src snk:Fin n→Point)
    (hsx:Antitone (fun i=>(src i).1)) (hsy:StrictMono (fun i=>(src i).2))
    (htx:StrictAnti (fun i=>(snk i).1)) (hty:StrictMono (fun i=>(snk i).2)) :
    (pathMatrix src snk).det=
      (Nat.card {F:PathFamily src snk (Equiv.refl _) //DisjointPaths src snk F}:ℤ) := by
  classical
  rw [determinant_noncollision_sum]
  have hsign:∀p:GoodFamily src snk,familySign p.val=1:=by
    intro p
    unfold familySign
    rw [noncollision_identity p.val hsx hsy htx hty p.property]
    exact by simp
  simp_rw [hsign]
  rw [sum_const,nsmul_eq_mul,mul_one,card_univ,←Nat.card_eq_fintype_card,
    Nat.card_congr (goodIdentityEquiv src snk hsx hsy htx hty)]

#print axioms lgv_ordered
end
end FMPShifted
