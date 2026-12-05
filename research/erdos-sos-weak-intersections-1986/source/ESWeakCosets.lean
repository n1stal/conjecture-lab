module
public import ESWeakBase
public import Mathlib.Algebra.Field.ZMod
@[expose] public section
namespace ErdosSos1986
open Finset Module
open scoped Classical

private def esDot {r:ℕ} (z:Fin r→ZMod 2) : (Fin r→ZMod 2)→ₗ[ZMod 2] ZMod 2 where
  toFun x := ∑ i,z i*x i
  map_add' x y := by simp [mul_add,sum_add_distrib]
  map_smul' a x := by simp [Finset.mul_sum,mul_left_comm]

/-- A square family of independent columns detects every binary row vector. -/
theorem basis_dot_zero {α:Type*} [Fintype α] {r:ℕ}
    (hcard:Fintype.card α=r) (M:α→(Fin r→ZMod 2))
    (hLI:LinearIndependent (ZMod 2) M) {z:Fin r→ZMod 2}
    (hz:∀ a, (∑ i,z i*M a i)=0) : z=0 := by
  classical
  let L:=esDot z
  let b:=basisOfLinearIndependentOfCardEqFinrank' (K:=ZMod 2) M hLI (by simpa using hcard)
  have hbfun : (b:α→(Fin r→ZMod 2))=M := by
    exact coe_basisOfLinearIndependentOfCardEqFinrank' (K:=ZMod 2) M hLI _
  have hL : L=0 := by
    apply b.ext
    intro i
    change L ((b:α→(Fin r→ZMod 2)) i)=0
    rw [hbfun]
    exact hz i
  funext i
  let e : Fin r→ZMod 2 := fun j=>if i=j then 1 else 0
  have hh : L e=0 := by rw [hL]; rfl
  change (∑ j, z j*(if i=j then 1 else 0))=0 at hh
  simpa [mul_ite] using hh

private noncomputable def esBit {α:Type*} [DecidableEq α] (S:Finset α) (a:α) :
    ZMod 2 := if a∈S then 1 else 0

/-- Griggs--Walker anticluster argument by explicit injection of all binary
translates of an admissible family back into the original cube. -/
theorem representable_weak_bound {α : Type*} [Fintype α] [DecidableEq α] {r:ℕ}
    {B F : Finset (Finset α)} (hB:B.Nonempty) (hU:Uniform r B)
    (hR:Representable r B) (hF:WeakOK B F) : F.card≤2^(Fintype.card α-r) := by
  classical
  obtain ⟨M,hM⟩:=hR
  let enc : F × (Fin r→ZMod 2) → (α→ZMod 2) :=
    fun p a=>esBit p.1.val a+∑ i,p.2 i*M a i
  have hinj : Function.Injective enc := by
    rintro ⟨S,z⟩ ⟨T,w⟩ he
    have hex : ∃ E∈B,∀a∈E,esBit S.val a=esBit T.val a := by
      by_cases hh:S.val=T.val
      · obtain ⟨E,hE⟩:=hB
        exact ⟨E,hE,fun a _=>by rw [hh]⟩
      · obtain ⟨E,hE,hsub⟩:=hF S.val S.property T.val T.property hh
        exact ⟨E,hE,fun a ha=>by simp [esBit,(mem_inter.mp (hsub ha)).1,(mem_inter.mp (hsub ha)).2]⟩
    obtain ⟨E,hE,hbit⟩:=hex
    have hz : z-w=0 := by
      apply basis_dot_zero (α:=E) (by simpa using hU E hE) (fun a:E=>M a.val) (hM E hE)
      intro a
      have hh:=congrFun he a.val
      change esBit S.val a.val+(∑ i,z i*M a.val i)=esBit T.val a.val+(∑ i,w i*M a.val i) at hh
      rw [hbit a.val a.property] at hh
      simpa only [Pi.sub_apply,sub_mul,sum_sub_distrib,sub_eq_zero] using add_left_cancel hh
    have hzw:=sub_eq_zero.mp hz
    subst w
    have hST:S.val=T.val := by
      ext a
      have hh:=congrFun he a
      change esBit S.val a+(∑ i,z i*M a i)=esBit T.val a+(∑ i,z i*M a i) at hh
      have hh':=add_right_cancel hh
      by_cases hs:a∈S.val <;> by_cases ht:a∈T.val <;> simp_all [esBit]
    exact Prod.ext (Subtype.ext hST) rfl
  have hc:=Fintype.card_le_of_injective enc hinj
  have hn : r≤Fintype.card α := by
    obtain ⟨E,hE⟩:=hB
    rw [←hU E hE]
    exact card_le_univ E
  have hc' : F.card*2^r≤2^(Fintype.card α) := by
    simpa [Fintype.card_prod,Fintype.card_pi_const,ZMod.card] using hc
  rw [←Nat.sub_add_cancel hn,pow_add] at hc'
  exact Nat.le_of_mul_le_mul_right hc' (by positivity)
end ErdosSos1986
#print axioms ErdosSos1986.representable_weak_bound
