module
public import ManyLabels

@[expose] public section
namespace BinaryTwoClub
open Matrix Finset
open scoped BigOperators
variable {K:Type*} [Field K] [CharP K 2]

omit [CharP K 2] in
theorem principal_reindex_generic {I J:Type*}[Fintype I][DecidableEq I][Fintype J][DecidableEq J]
    (A:Matrix J J K) (e:I↪J) (S:Finset I):
    principal (A.submatrix e e) S=principal A (S.map e) := by
  classical
  unfold principal
  rw [←Matrix.det_submatrix_equiv_self (S.equivMap e)
    (A.submatrix (Subtype.val:S.map e→J) (Subtype.val:S.map e→J))]
  congr 1

theorem many_label_principal_impossible_fin (m:ℕ) (hm:3≤m)
    (M:Matrix (Fin (m+2)) (Fin (m+2)) K) (a:Fin m→Fin (m+2)→K)
    (ha:∀i,Function.Injective (fun r=>a r i))
    (h:∀S:Finset (Fin (m+2)),principal M S=∑r:Fin m,∏i∈S,a r i):False := by
  classical
  let J := Fin (m-3)
  let e : GI J ≃ Fin (m+2) := Fintype.equivOfCardEq (by simp [J,GI];omega)
  let f : Fin 3⊕J ≃ Fin m := Fintype.equivOfCardEq (by simp [J];omega)
  let B := M.submatrix e e
  let b : (Fin 3⊕J)→GI J→K := fun r i=>a (f r) (e i)
  have hb :∀i,Function.Injective (fun r=>b r i) :=
    fun i r s hh=>f.injective (ha (e i) hh)
  apply many_label_principal_impossible B b hb
  intro S
  have hp:=principal_reindex_generic M e.toEmbedding S
  change principal B S=principal M (S.map e.toEmbedding) at hp
  rw [hp,h]
  refine (Fintype.sum_equiv f (fun r:Fin 3⊕J=>∏i∈S,b r i)
    (fun r:Fin m=>∏i∈S.map e.toEmbedding,a r i) ?_).symm
  intro r
  rw [Finset.prod_map]
  rfl

#print axioms many_label_principal_impossible_fin
end BinaryTwoClub
