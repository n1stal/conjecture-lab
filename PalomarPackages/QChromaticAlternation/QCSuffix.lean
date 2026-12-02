module
public import QCOrientation
public import QCSummation
public import Mathlib.Algebra.BigOperators.Fin
@[expose] public section
open Finset Function
namespace QC
set_option linter.unusedSectionVars false
variable {V:Type*} [Fintype V] [DecidableEq V]

def totalWeight (w:V→ℕ) : ℕ := ∑ v:V,w v
def suffixWeight (w:V→ℕ) (σ:Perm V) (i:Fin (Fintype.card V)) : ℕ :=
  ∑ j ∈ univ.filter (fun j:Fin (Fintype.card V)=>i≤j),w (σ j)

theorem suffix_pos (w:V→ℕ) (hw:∀v,0<w v) (σ:Perm V) (i:Fin (Fintype.card V)) :
    0<suffixWeight w σ i :=
  lt_of_lt_of_le (hw (σ i)) (single_le_sum (f:=fun j=>w (σ j))
    (fun _ _=>Nat.zero_le _) (mem_filter.mpr ⟨mem_univ _,le_rfl⟩))

theorem suffix_le (w:V→ℕ) (σ:Perm V) (i:Fin (Fintype.card V)) :
    suffixWeight w σ i ≤ totalWeight w := by
  unfold suffixWeight totalWeight
  rw [← Fintype.sum_equiv σ (fun j=>w (σ j)) w (by intro j; rfl)]
  exact sum_le_sum_of_subset (filter_subset _ _)

theorem suffix_zero (w:V→ℕ) (σ:Perm V) (i:Fin (Fintype.card V)) (hi:i.val=0) :
    suffixWeight w σ i = totalWeight w := by
  unfold suffixWeight totalWeight
  have h : univ.filter (fun j:Fin (Fintype.card V)=>i≤j) = univ := by
    apply filter_true_of_mem
    intro j _
    change i.val ≤ j.val
    omega
  rw [h]
  exact Fintype.sum_equiv σ _ _ (by intro j; rfl)

theorem suffix_strictAnti (w:V→ℕ) (hw:∀v,0<w v) (σ:Perm V) :
    StrictAnti (suffixWeight w σ) := by
  intro i j hij
  unfold suffixWeight
  have hsub : (univ.filter (fun k:Fin (Fintype.card V)=>j≤k)) ⊆
      univ.filter (fun k:Fin (Fintype.card V)=>i≤k) := by
    intro k hk
    exact mem_filter.mpr ⟨mem_univ _,(le_of_lt hij).trans (mem_filter.mp hk).2⟩
  have hnot : i ∉ univ.filter (fun k:Fin (Fintype.card V)=>j≤k) := by simp [not_le.mpr hij]
  have hins : insert i (univ.filter (fun k:Fin (Fintype.card V)=>j≤k)) ⊆
      univ.filter (fun k:Fin (Fintype.card V)=>i≤k) :=
    insert_subset_iff.mpr ⟨by simp,hsub⟩
  have hle := sum_le_sum_of_subset (f:=fun k=>w (σ k)) hins
  rw [sum_insert hnot] at hle
  have hp:=hw (σ i)
  omega

def gapOffset (w:V→ℕ) (σ τ:Perm V) : ℕ :=
  ∑ i:Fin (Fintype.card V),tieGap σ τ i * suffixWeight w σ i

def reverseOffset (w:V→ℕ) (σ τ:Perm V) : ℕ :=
  ∑ i ∈ univ.filter (fun i:Fin (Fintype.card V)=> 0 < i.val),
    (1-tieGap σ τ i)*suffixWeight w σ i

theorem tieGap_le (σ τ:Perm V) (i:Fin (Fintype.card V)) : tieGap σ τ i ≤1 := by
  unfold tieGap; split
  · split <;> omega
  · omega

theorem sumSuffix_eq (w:V→ℕ) (σ τ:Perm V) :
    ∑ i:Fin (Fintype.card V),suffixWeight w σ i =
      totalWeight w + gapOffset w σ τ + reverseOffset w σ τ := by
  classical
  unfold gapOffset reverseOffset
  rw [sum_filter,add_assoc,← sum_add_distrib]
  have he : (∑ i:Fin (Fintype.card V),
      (tieGap σ τ i * suffixWeight w σ i +
      if 0 < i.val then (1-tieGap σ τ i)*suffixWeight w σ i else 0)) =
    ∑ i:Fin (Fintype.card V), if 0 < i.val then suffixWeight w σ i else 0 := by
    apply sum_congr rfl
    intro i _
    by_cases hi:0 < i.val
    · simp only [hi,ite_true]
      rw [← add_mul, Nat.add_sub_of_le (tieGap_le σ τ i),one_mul]
    · simp [hi,tieGap]
  rw [he]
  have hsplit : (∑ i:Fin (Fintype.card V),suffixWeight w σ i) =
    (∑ i:Fin (Fintype.card V),if 0 < i.val then 0 else suffixWeight w σ i) +
    ∑ i:Fin (Fintype.card V),if 0 < i.val then suffixWeight w σ i else 0 := by
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro i _; split <;> simp_all
  rw [hsplit]
  congr 1
  by_cases hn : 0<Fintype.card V
  · let i : Fin (Fintype.card V) := ⟨0,hn⟩
    rw [sum_eq_single i]
    · simp [i,suffix_zero w σ i rfl]
    · intro j _ hj
      have hj0 : 0 < j.val:=Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
      simp [hj0]
    · simp
  · have hcard : Fintype.card V=0:=by omega
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    have : IsEmpty (Fin (Fintype.card V)) := by simp
    simp [totalWeight]

theorem weightSum_gap (w:V→ℕ) (σ τ:Perm V) (g:Fin (Fintype.card V)→ℕ) :
    weightSum w (gapColor σ τ g) =
      gapOffset w σ τ + weightSum (suffixWeight w σ) g := by
  unfold weightSum gapOffset
  rw [← Fintype.sum_equiv σ
    (fun i=> w (σ i)*gapColor σ τ g (σ i)) _ (by intro i; rfl)]
  simp_rw [gapColor_apply,cum, mul_sum]
  simp_rw [sum_filter]
  rw [sum_comm]
  have h : (∑ j:Fin (Fintype.card V),∑ i:Fin (Fintype.card V),
      if j ≤ i then w (σ i)*(g j+tieGap σ τ j) else 0) =
    ∑ j:Fin (Fintype.card V), (g j+tieGap σ τ j)*suffixWeight w σ j := by
    apply sum_congr rfl
    intro j _
    unfold suffixWeight
    rw [mul_sum,sum_filter]
    apply sum_congr rfl
    intro i _
    split <;> simp_all [mul_comm]
  rw [h]
  simp_rw [add_mul,mul_comm (g _) _]
  rw [sum_add_distrib, add_comm]
end QC
