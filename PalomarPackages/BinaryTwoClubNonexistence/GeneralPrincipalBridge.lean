module
public import FivePrincipalBridge
@[expose] public section
namespace BinaryTwoClub
open Matrix Finset
open scoped BigOperators
variable {K:Type*} [Field K] [CharP K 2]

theorem general_principal_reduce {m n:ℕ}(hn:m+3≤n)(A:Matrix (Fin n) (Fin n) K)
    (r:Fin m→K)(hr:Function.Injective r)
    (hp:∀S:Finset (Fin n),S≠univ→principal A S=∑ j:Fin m,(r j)^(powerWeight S)) :
    ∃ B:Matrix (Fin (m+2)) (Fin (m+2)) K, ∃ a:Fin m→Fin (m+2)→K,
      (∀ i,Function.Injective (fun j=>a j i)) ∧
      ∀ S:Finset (Fin (m+2)), principal B S=∑j:Fin m,∏ i∈S,a j i := by
  let e:Fin (m+2)↪Fin n := Fin.castLEEmb (show m+2≤n by omega)
  let a:Fin m→Fin (m+2)→K := fun j i=>(r j)^(2^(e i).val)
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

#print axioms general_principal_reduce
end BinaryTwoClub
