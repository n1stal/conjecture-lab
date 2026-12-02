module
public import PowerWeight
public import Mathlib.Algebra.CharP.Reduced

@[expose] public section
namespace BinaryTwoClub
open Matrix Finset
open scoped BigOperators

variable {K:Type*}[Field K][CharP K 2]

omit [CharP K 2] in
theorem principal_restrict {m n:ℕ}(A:Matrix (Fin n) (Fin n) K)
    (e:Fin m↪Fin n)(S:Finset (Fin m)) :
    principal (A.submatrix e e) S = principal A (S.map e) := by
  classical
  unfold principal
  rw [←Matrix.det_submatrix_equiv_self (S.equivMap e) (A.submatrix (Subtype.val : S.map e→Fin n) (Subtype.val : S.map e→Fin n))]
  congr 1

theorem five_principal_reduce {n:ℕ}(hn:6≤n)(A:Matrix (Fin n) (Fin n) K)
    (r:Fin 3→K)(hr:Function.Injective r)
    (hp:∀S:Finset (Fin n),S≠univ→principal A S=∑ j:Fin 3,(r j)^(powerWeight S)) :
    ∃ B:Matrix (Fin 5) (Fin 5) K, ∃ a:Fin 3→Fin 5→K,
      (∀ i,Function.Injective (fun j=>a j i)) ∧
      ∀ S:Finset (Fin 5), principal B S=∑j:Fin 3,∏ i∈S,a j i := by
  let e:Fin 5↪Fin n := Fin.castLEEmb (show 5≤n by omega)
  let a:Fin 3→Fin 5→K := fun j i=>(r j)^(2^(e i).val)
  refine ⟨A.submatrix e e,a,?_,?_⟩
  · intro i j k h
    apply hr
    exact iterateFrobenius_inj K 2 (e i).val h
  · intro S
    have hS : S.map e ≠ (univ:Finset (Fin n)) := by
      intro h
      have hc := congrArg Finset.card h
      rw [Finset.card_map,Finset.card_univ,Fintype.card_fin] at hc
      have hl := Finset.card_le_univ S
      rw [Fintype.card_fin] at hl
      omega
    rw [principal_restrict, hp _ hS]
    apply Finset.sum_congr rfl
    intro j _
    simp [a,powerWeight,Finset.prod_pow_eq_pow_sum]

#print axioms five_principal_reduce
end BinaryTwoClub
