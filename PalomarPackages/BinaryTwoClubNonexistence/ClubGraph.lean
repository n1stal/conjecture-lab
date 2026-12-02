module
public import ClubFibers
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Tactic.LinearCombination
@[expose] public section
namespace BinaryTwoClub
open Module Classical Finset Polynomial
noncomputable section
set_option linter.unusedSectionVars false
variable {K:Type*} [Field K] [Fintype K] [CharP K 2] [Algebra (ZMod 2) K]

def slopePoly (f:K→ₗ[ZMod 2] K) : Polynomial K := ∏ x:Kˣ, (X+C (slope f x))

theorem slopePoly_fibers (f:K→ₗ[ZMod 2] K) :
    slopePoly f = ∏ a:K,(X+C a)^fiberSize f a := by
  unfold slopePoly fiberSize
  rw [←Finset.prod_fiberwise' Finset.univ (slope f) (fun a:K=>X+C a)]
  simp

theorem all_field_linear_factors :
    (∏ a:K,(X+C a))=(X^Fintype.card K+X : Polynomial K) := by
  have hq : 1<Fintype.card K := Fintype.one_lt_card
  let p : Polynomial K := X^Fintype.card K-X
  have hp : p.Monic := monic_X_pow_sub (by
    rw [degree_X]; exact_mod_cast hq)
  have hroots : p.roots= (Finset.univ : Finset K).val := FiniteField.roots_X_pow_card_sub_X K
  have hdeg : p.natDegree=Fintype.card K := natDegree_X_pow_sub_X hq
  have hcard : p.roots.card=p.natDegree := by rw [hroots,hdeg]; simp
  have hp' := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp hcard
  rw [hroots] at hp'
  change (∏ a:K,(X-C a))=p at hp'
  have hneg (P:Polynomial K) : -P=P := by
    have h : (2:Polynomial K)=0 := by exact CharP.cast_eq_zero (Polynomial K) 2
    exact neg_eq_of_add_eq_zero_left (by rw [←two_mul,h,zero_mul])
  simp_rw [sub_eq_add_neg,hneg] at hp'
  unfold p at hp'
  rw [sub_eq_add_neg,hneg] at hp'
  exact hp'

theorem prod_pow_mem (S:Finset K)(m:ℕ) :
    (∏a:K,(X+C a)^(if a∈S then m else 0 : ℕ))=
      ∏a∈S,(X+C a)^m := by
  calc
    _ = ∏a:K, if a∈S then (X+C a)^m else 1 := by
      apply Finset.prod_congr rfl
      intro a _
      by_cases h:a∈S <;> simp [h]
    _ = _ := Finset.prod_ite_mem_eq _ _

theorem slope_product_normalized (f:K→ₗ[ZMod 2]K)(u v w:K)
    (hu:u≠0)(hv:v≠0)(huv:u≠v)(hwu:w≠u)(hwv:w≠v)(hwz:w≠u+v)
    (hf:∀a:K,fiberSize f a=(if a=w then 3 else if a=u∨a=v∨a=u+v then 0 else 1)) :
    slopePoly f * ((X+C u)*(X+C v)*(X+C (u+v))) =
      (X^Fintype.card K+X)*(X+C w)^2 := by
  let S:Finset K:={u,v,u+v}
  have h1 : u≠u+v := by intro he; exact hv (by linear_combination he.symm)
  have h2 : v≠u+v := by intro he; exact hu (by linear_combination he.symm)
  have hS (a:K) : a∈S↔a=u∨a=v∨a=u+v := by simp [S]
  have hM : (∏ a:K,(X+C a)^(if a∈S then 1 else 0 :ℕ)) =
      (X+C u)*(X+C v)*(X+C (u+v)) := by
    rw [prod_pow_mem]
    simp [S,Finset.prod_insert,huv,h1,h2,mul_assoc]
  have hW : (∏a:K,(X+C a)^(if a=w then 2 else 0:ℕ))=(X+C w)^2 := by
    simp
  rw [slopePoly_fibers,←hM,←hW,←all_field_linear_factors,←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro a _
  by_cases ha:a=w
  · subst a
    simp [hf,hS,hwu,hwv,hwz]
    ring
  · by_cases hb:a=u∨a=v∨a=u+v <;> simp [hf,hS,ha,hb]

theorem club_slopes (n:ℕ)(U:Submodule (ZMod 2) (K×K))
    (hc:Fintype.card K=2^n)(hu:IsTwoClub n U) :
    ∃ (f:K→ₗ[ZMod 2] K) (u v w:K),u≠0 ∧ v≠0 ∧ u≠v ∧
      w≠u ∧ w≠v ∧ w≠u+v ∧
      (∏ x:Kˣ,(X+C (f (x:K)/(x:K)))) * ((X+C u)*(X+C v)*(X+C (u+v))) =
      (X^(2^n)+X)*(X+C w)^2 := by
  obtain ⟨f,u,v,w,hu0,hv0,huv,hwu,hwv,hwz,hf⟩:=normalized_fibers n U hu hc
  refine ⟨f,u,v,w,hu0,hv0,huv,hwu,hwv,hwz,?_⟩
  have hs:=slope_product_normalized f u v w hu0 hv0 huv hwu hwv hwz hf
  rw [hc] at hs
  exact hs

#print axioms club_slopes
end
end BinaryTwoClub
