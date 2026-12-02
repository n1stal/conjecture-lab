module
public import ClubPrincipal
public import FivePrincipalBridge
public import RayleighPrincipal
public import MooreProduct
@[expose] public section
namespace BinaryTwoClub
open Classical Finset Matrix Polynomial Module
noncomputable section
set_option linter.unusedSectionVars false
variable {K:Type*} [Field K] [CharP K 2] [Algebra (ZMod 2) K] [Fintype K]

theorem missing_three_injective (u v:K)(hu:u≠0)(hv:v≠0)(huv:u≠v):
    Function.Injective (![u,v,u+v]:Fin 3→K) := by
  have h1:u≠u+v:=by intro h;apply hv;linear_combination -h
  have h2:v≠u+v:=by intro h;apply hu;linear_combination -h
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [Matrix.cons_val_zero,Matrix.cons_val_one]

theorem normalized_slope_impossible {n:ℕ}(hn:6≤n)(hcard:Fintype.card K=2^n)
    (b:Module.Basis (Fin n) (ZMod 2) K)(f:K→ₗ[ZMod 2] K)(u v w:K)
    (hu:u≠0)(hv:v≠0)(huv:u≠v)
    (h:(∏ x:Kˣ,(X+C (f (x:K)/(x:K))))*((X+C u)*(X+C v)*(X+C (u+v))) =
      (X^(2^n)+X)*(X+C w)^2): False := by
  let _ := Classical.decEq K
  obtain ⟨A,hA,hF⟩:=exists_moore_slope_matrix hcard b f
  change dicksonPolynomial A= _ at hA
  rw [←hA] at h
  have hh (r:K):r^(2^n)=r:=by rw [←hcard,FiniteField.pow_card]
  have hr:=missing_three_injective u v hu hv huv
  obtain ⟨B,a,ha,hB⟩:=five_principal_reduce hn A ![u,v,u+v] hr (by
    intro S hS; rw [club_principal hn A hF u v w hh h S hS]; simp [Fin.sum_univ_three])
  exact principal_sum_impossible B a ha hB

theorem field_finrank_two {n:ℕ}(hc:Fintype.card K=2^n): finrank (ZMod 2) K=n := by
  have h:=Module.card_eq_pow_finrank (K:=ZMod 2) (V:=K)
  rw [ZMod.card,hc] at h
  exact (Nat.pow_right_injective (by decide : 1<2) h).symm

#print axioms normalized_slope_impossible
end
end BinaryTwoClub
