module
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section
namespace LWWAlgebra
open Finset Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {E:Type*} [Fintype E] [DecidableEq E]

def rk (M:Matroid E)(A:Finset E):ℕ := (M.eRk (A:Set E)).toNat

def cl (M:Matroid E)(A:Finset E):Finset E :=
  univ.filter (fun e=>e∈M.closure (A:Set E))

def flat (M:Matroid E)(A:Finset E):Prop:=cl M A=A

theorem eRk_finite (M:Matroid E)(A:Set E):M.eRk A≠⊤ :=
  ((M.eRk_le_encard A).trans_lt (Set.Finite.encard_lt_top (Set.toFinite A))).ne

@[simp] theorem mem_cl (M:Matroid E)(A:Finset E)(x:E):
    x∈cl M A ↔ x∈M.closure (A:Set E) := by simp [cl]

@[simp] theorem coe_cl (M:Matroid E)(A:Finset E):
    (cl M A:Set E)=M.closure (A:Set E) := by ext x; simp

theorem cl_extensive (M:Matroid E)(hG:M.E=Set.univ)(A:Finset E):A⊆cl M A := by
  intro e he
  apply (mem_cl _ _ _).2
  exact M.mem_closure_of_mem (show e∈(A:Set E) from he) (by rw [hG]; exact Set.subset_univ _)

theorem cl_mono (M:Matroid E){A B:Finset E}(h:A⊆B):cl M A⊆cl M B := by
  intro x hx
  exact (mem_cl _ _ _).2 (M.closure_mono (Finset.coe_subset.mpr h) ((mem_cl _ _ _).1 hx))

@[simp] theorem cl_idempotent (M:Matroid E)(A:Finset E):cl M (cl M A)=cl M A := by
  apply Finset.coe_inj.mp
  simp

theorem cl_union_cl_right (M:Matroid E)(A B:Finset E):cl M (A∪cl M B)=cl M (A∪B) := by
  apply Finset.coe_inj.mp; simp

theorem cl_union_cl_left (M:Matroid E)(A B:Finset E):cl M (cl M A∪B)=cl M (A∪B) := by
  apply Finset.coe_inj.mp; simp

@[simp] theorem cl_univ (M:Matroid E)(hG:M.E=Set.univ):cl M univ=univ := by
  apply Finset.coe_inj.mp; simp [hG]

@[simp] theorem rk_empty (M:Matroid E):rk M ∅=0 := by simp [rk]

@[simp] theorem rk_cl (M:Matroid E)(A:Finset E):rk M (cl M A)=rk M A := by simp [rk]

theorem rk_mono (M:Matroid E){A B:Finset E}(h:A⊆B):rk M A≤rk M B :=
  ENat.toNat_le_toNat (M.eRk_mono (Finset.coe_subset.mpr h)) (eRk_finite _ _)

theorem rk_le_card (M:Matroid E)(A:Finset E):rk M A≤A.card := by
  have hh:=M.eRk_le_encard (A:Set E)
  rw [Set.encard_coe_eq_coe_finsetCard] at hh
  exact ENat.toNat_le_toNat hh (ENat.natCast_ne_top _)

theorem rk_submod (M:Matroid E)(A B:Finset E):
    rk M (A∩B)+rk M (A∪B)≤rk M A+rk M B := by
  have h:=M.eRk_submod (A:Set E) (B:Set E)
  rw [←Finset.coe_inter,←Finset.coe_union] at h
  have hfin : M.eRk (A:Set E)+M.eRk (B:Set E)≠⊤ := by
    rw [←ENat.natCast_toNat (eRk_finite M (A:Set E)),←ENat.natCast_toNat (eRk_finite M (B:Set E)),←ENat.natCast_add]
    exact ENat.natCast_ne_top _
  have h':=(ENat.toNat_le_toNat h hfin)
  rw [ENat.toNat_add (eRk_finite M _) (eRk_finite M _),ENat.toNat_add (eRk_finite M _) (eRk_finite M _)] at h'
  exact h'

theorem rk_union_le (M:Matroid E)(A B:Finset E):rk M (A∪B)≤rk M A+rk M B := by
  have h:=rk_submod M A B
  omega

theorem rk_union_card (M:Matroid E)(A B:Finset E):rk M (A∪B)≤rk M A+B.card :=
  (rk_union_le M A B).trans (Nat.add_le_add_left (rk_le_card M B) _)

theorem rk_insert_cl (M:Matroid E)(A:Finset E)(e:E)(h:e∈cl M A):
    rk M (insert e A)=rk M A := by
  unfold rk
  rw [Finset.coe_insert,←M.eRk_closure_eq (insert e (A:Set E)),
    M.closure_insert_eq_of_mem_closure ((mem_cl _ _ _).1 h),M.eRk_closure_eq]

theorem rk_insert_not_cl (M:Matroid E)(hG:M.E=Set.univ)(A:Finset E)(e:E)(h:e∉cl M A):
    rk M (insert e A)=rk M A+1 := by
  have he:e∈M.E\M.closure (A:Set E):=⟨by rw [hG]; exact Set.mem_univ _,fun he=>h ((mem_cl _ _ _).2 he)⟩
  have hr:=M.eRk_insert_eq_add_one he
  unfold rk
  rw [Finset.coe_insert,hr,ENat.toNat_add (eRk_finite M _) (by decide)]
  rfl

def join (M:Matroid E)(A B:Finset E):Finset E:=cl M (A∪B)

theorem join_flat (M:Matroid E)(A B:Finset E):flat M (join M A B):=cl_idempotent _ _
theorem join_assoc (M:Matroid E)(A B C:Finset E):
    join M (join M A B) C=join M A (join M B C) := by
  unfold join
  rw [cl_union_cl_left,cl_union_cl_right,union_assoc]

theorem join_comm (M:Matroid E)(A B:Finset E):join M A B=join M B A := by simp [join,union_comm]

theorem join_mono (M:Matroid E){A B C D:Finset E}(h:A⊆C)(g:B⊆D):
    join M A B⊆join M C D:=cl_mono _ (union_subset_union h g)

theorem subset_join_left (M:Matroid E)(hG:M.E=Set.univ)(A B:Finset E):A⊆join M A B :=
  subset_union_left.trans (cl_extensive M hG _)
theorem subset_join_right (M:Matroid E)(hG:M.E=Set.univ)(A B:Finset E):B⊆join M A B :=
  subset_union_right.trans (cl_extensive M hG _)

theorem join_unit (M:Matroid E)(A:Finset E)(h:flat M A):join M (cl M ∅) A=A := by
  unfold join
  rw [cl_union_cl_left,empty_union]
  exact h

theorem join_rk_le (M:Matroid E)(A B:Finset E):rk M (join M A B)≤rk M A+rk M B := by
  simpa [join] using rk_union_le M A B

theorem bottom_subset_flat (M:Matroid E){A:Finset E}(h:flat M A):cl M ∅⊆A := by
  rw [←h]
  exact cl_mono M (empty_subset _)

end
end LWWAlgebra
