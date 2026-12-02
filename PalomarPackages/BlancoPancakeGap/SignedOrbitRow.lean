module

public import SignedOrbitSparse

@[expose] public section

-- These options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
namespace Pancake
open scoped BigOperators Matrix ComplexOrder
open Finset
set_option maxHeartbeats 3000000

def subEntry {N:ℕ} (row:List ℤ) (z:Fin N×ℤ):List ℤ :=
  row.set z.1.val (row.getD z.1.val 0-z.2)

theorem subEntry_length {N:ℕ} (row:List ℤ) (z:Fin N×ℤ):
    (subEntry row z).length=row.length := by simp [subEntry]

theorem subEntry_get {N:ℕ} (row:List ℤ) (hr:row.length=N) (z:Fin N×ℤ) (j:Fin N):
    (subEntry row z).getD j.val 0=row.getD j.val 0-(if z.1=j then z.2 else 0) := by
  unfold subEntry
  by_cases h:z.1=j
  · rw [ite_eq_left h,←h]
    have hz:z.1.val<row.length := by omega
    simp only [List.getD_eq_getElem?_getD,List.getElem?_set_self hz,Option.getD_some]
  · have hn:z.1.val≠j.val := fun he=>h (Fin.ext he)
    simp only [List.getD_eq_getElem?_getD,List.getElem?_set_ne hn,ite_eq_right h,sub_zero]

theorem foldSub_length {N:ℕ} (terms:List (Fin N×ℤ)) (row:List ℤ):
    (terms.foldl subEntry row).length=row.length := by
  induction terms generalizing row with
  | nil => rfl
  | cons x t ih => simp [List.foldl_cons,ih,subEntry_length]

theorem foldSub_get {N:ℕ} (terms:List (Fin N×ℤ)) (row:List ℤ) (hr:row.length=N) (j:Fin N):
    (terms.foldl subEntry row).getD j.val 0 =
      row.getD j.val 0-(terms.map (fun z=>if z.1=j then z.2 else 0)).sum := by
  induction terms generalizing row with
  | nil => simp
  | cons x t ih =>
    simp only [List.foldl_cons,List.map_cons,List.sum_cons]
    rw [ih _ (by simpa [subEntry_length] using hr),subEntry_get row hr]
    ring

def quotientRow {N n:ℕ} (T:Fin N→Fin n→Fin N×Fin 4) (v:Fin N→Fin n→ℤ)
    (D:ℤ) (b:Fin 4) (i:Fin N) : List ℤ :=
  (List.ofFn (fun k:Fin n=>((T i k).1,D*(hadSign b (T i k).2*v i k)))).foldl
    subEntry (List.ofFn (fun j:Fin N=>D*(if i=j then (n:ℤ)-1 else 0)))

theorem quotientRow_eq {N n:ℕ} (T:Fin N→Fin n→Fin N×Fin 4) (v:Fin N→Fin n→ℤ)
    (D:ℤ) (b:Fin 4) (i:Fin N) :
    quotientRow T v D b i=List.ofFn (fun j:Fin N=>D*quotientBlock T v b i j) := by
  unfold quotientRow
  apply List.ext_getElem
  · simp only [foldSub_length,List.length_ofFn]
  · intro j hj hj'
    have hjN:j<N := by simpa using hj'
    let j' : Fin N:=⟨j,hjN⟩
    rw [List.getElem_eq_getD 0,List.getElem_ofFn]
    change _ = D*quotientBlock T v b i j'
    rw [foldSub_get _ _ (by simp) j']
    simp only [List.getD_eq_getElem?_getD,List.getElem?_ofFn,j'.isLt,dite_true,Option.getD_some,List.map_ofFn,List.sum_ofFn]
    unfold quotientBlock
    rw [mul_sub,mul_sum]
    congr 1
    apply sum_congr rfl
    intro k hk
    dsimp only [Function.comp_apply]
    split_ifs <;> ring
end Pancake
