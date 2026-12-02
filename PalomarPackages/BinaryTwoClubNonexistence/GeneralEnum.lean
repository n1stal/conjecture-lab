module
public import GeneralPrincipalBridge
@[expose] public section
namespace BinaryTwoClub
open Finset Matrix
variable {K:Type*} [Field K] [CharP K 2]

theorem proper_principal_enum {n m:ℕ}(hm:m+3≤n)(A:Matrix (Fin n) (Fin n) K)
    (S:Finset K)(hS:S.card=m)
    (hp:∀T:Finset (Fin n),T≠univ→principal A T=∑r∈S,r^(powerWeight T)) :
    ∃ B:Matrix (Fin (m+2)) (Fin (m+2)) K,∃ a:Fin m→Fin (m+2)→K,
      (∀i,Function.Injective (fun j=>a j i)) ∧
      ∀T:Finset (Fin (m+2)),principal B T=∑j:Fin m,∏i∈T,a j i := by
  classical
  let e:Fin m≃↥S:=(Fintype.equivFinOfCardEq (by simpa using hS)).symm
  let r:Fin m→K:=fun i=>(e i).val
  have hr:Function.Injective r:=Subtype.val_injective.comp e.injective
  apply general_principal_reduce hm A r hr
  intro T hT
  rw [hp T hT]
  rw [←Finset.sum_attach]
  exact (Fintype.sum_equiv e (fun i=>r i^powerWeight T) (fun x:↥S=>x.val^powerWeight T) (fun _=>rfl)).symm

#print axioms proper_principal_enum
end BinaryTwoClub
