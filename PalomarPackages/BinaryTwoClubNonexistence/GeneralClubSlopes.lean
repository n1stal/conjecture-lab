module
public import GeneralClubGraph
@[expose] public section
namespace BinaryTwoClub
open Module Classical Finset Polynomial
noncomputable section
set_option linter.unusedSectionVars false
variable {K:Type*} [Field K] [Fintype K] [CharP K 2] [Algebra (ZMod 2) K]

theorem missing_card_general (f:K→ₗ[ZMod 2]K)(w:K)(m:ℕ)(hm:0<m)
    (hw:fiberSize f w=m)(ho:∀a,a≠w→fiberSize f a≤1) :
    (missingValues f).card=m := by
  have h (a:K) : fiberSize f a+(if a∈missingValues f then 1 else 0) =
      1 + (if a=w then m-1 else 0) := by
    by_cases ha:a=w
    · subst a
      simp [missingValues,hw,show m≠0 by omega]
      omega
    · have hh:=ho a ha
      by_cases hz:fiberSize f a=0
      · simp [missingValues,hz,ha]
      · have hh':fiberSize f a=1:=by omega
        simp [missingValues,hh',ha]
  have hs:=Finset.sum_congr (rfl: (Finset.univ:Finset K)=Finset.univ) (fun a _=>h a)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hs
  have h1:(∑ a:K,if a∈missingValues f then (1:ℕ) else 0)=(missingValues f).card := by simp
  have h2:(∑ a:K,if a=w then (m-1:ℕ) else 0)=m-1 := by simp
  rw [h1,h2,sum_fiberSize] at hs
  have hsum : Fintype.card K-1+(missingValues f).card=Fintype.card K+(m-1) := by simpa [h1,h2] using hs
  have hcard:0<Fintype.card K:=Fintype.card_pos
  omega

theorem slope_product_general (f:K→ₗ[ZMod 2]K)(w:K)(m:ℕ)(hm:0<m)
    (hw:fiberSize f w=m)(ho:∀a,a≠w→fiberSize f a≤1) :
    slopePoly f * (∏r∈missingValues f,(X+C r)) =
      (X^Fintype.card K+X)*(X+C w)^(m-1) := by
  let S:=missingValues f
  have hM : (∏ a:K,(X+C a)^(if a∈S then 1 else 0 :ℕ)) =
      ∏r∈S,(X+C r) := by rw [prod_pow_mem]; simp
  have hW : (∏a:K,(X+C a)^(if a=w then m-1 else 0:ℕ))=(X+C w)^(m-1) := by simp
  change slopePoly f * (∏r∈S,(X+C r)) = _
  rw [slopePoly_fibers,←hM,←hW,←all_field_linear_factors,←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro a _
  rw [←pow_add,←pow_succ']
  congr 1
  by_cases ha:a=w
  · subst a
    simp [S,missingValues,hw,show m≠0 by omega]
    omega
  · have h:=ho a ha
    by_cases hz:fiberSize f a=0
    · simp [S,missingValues,hz,ha]
    · have he:fiberSize f a=1:=by omega
      simp [S,missingValues,he,ha]

theorem club_slopes_general (k n:ℕ)(hk:0<k)(U:Submodule (ZMod 2) (K×K))
    (hc:Fintype.card K=2^n)(hu:IsClub k n U) :
    ∃ (f:K→ₗ[ZMod 2]K) (S:Finset K) (w:K),S.card=2^k-1 ∧ w∉S ∧
      (∏ x:Kˣ,(X+C (f (x:K)/(x:K))))*(∏r∈S,(X+C r))=
        (X^(2^n)+X)*(X+C w)^(2^k-2) := by
  obtain ⟨f,w,hw,ho⟩:=slope_fiber_spectrum_general k n hk U hu hc
  have hwp:fiberSize f w=2^k-1:=(fiberSize_eq f w).trans hw
  have hop (a:K)(ha:a≠w):fiberSize f a≤1:=(fiberSize_eq f a).trans_le (ho a ha)
  have hp : 1<2^k:=Nat.one_lt_pow (by omega) (by decide : 1<(2:ℕ))
  have hm:0<2^k-1:=by omega
  refine ⟨f,missingValues f,w,missing_card_general f w _ hm hwp hop,?_,?_⟩
  · simp [missingValues,hwp,show 2^k-1≠0 by omega]
  · have h:=slope_product_general f w _ hm hwp hop
    rw [hc,show 2^k-1-1=2^k-2 by omega] at h
    exact h

#print axioms club_slopes_general
end
end BinaryTwoClub
