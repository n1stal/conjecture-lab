module
public import GeneralClubSlopes
public import GeneralPrincipal
public import GeneralEnum
public import ClubAlgebra
public import DicksonFrobenius
@[expose] public section
namespace BinaryTwoClub
open Classical Finset Matrix Polynomial Module
noncomputable section
variable {K:Type*} [Field K] [CharP K 2] [Algebra (ZMod 2) K] [Fintype K]
set_option linter.unusedSectionVars false

theorem general_club_matrix_data {k n:ℕ}(hk:2≤k)(hn:2^k+2≤n)
    (hc:Fintype.card K=2^n)(U:Submodule (ZMod 2) (K×K))(hu:IsClub k n U) :
    ∃ B:Matrix (Fin (2^k-1+2)) (Fin (2^k-1+2)) K,
      ∃ a:Fin (2^k-1)→Fin (2^k-1+2)→K,
      (∀ i,Function.Injective (fun j=>a j i)) ∧
      ∀T:Finset (Fin (2^k-1+2)),principal B T=∑j:Fin (2^k-1),∏i∈T,a j i := by
  let _:=Classical.decEq K
  obtain ⟨f,S,w,hS,_,h⟩:=club_slopes_general k n (by omega) U hc hu
  let b:=Module.finBasisOfFinrankEq (ZMod 2) K (field_finrank_two hc)
  let A:=mooreTransform b f
  have hA:dicksonPolynomial A=∏ x:Kˣ,(X+C (f (x:K)/(x:K))) := moore_transform_product b f
  rw [←hA] at h
  have hd:=dickson_reverse_coeff_double A (mooreTransform_frob hc b f)
  have hpow(r:K):r^(2^n)=r:=by rw [←hc,FiniteField.pow_card]
  have hp:=general_club_principal hk hn A S w hS hd hpow h
  have hpos:0<2^k:=pow_pos (by decide : 0<(2:ℕ)) _
  apply proper_principal_enum (m:=2^k-1) (n:=n) (by omega) A S hS hp

#print axioms general_club_matrix_data
end
end BinaryTwoClub
