module

public import PancakeMixed

@[expose] public section

-- These seven options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false

namespace Pancake
open scoped BigOperators
open Finset
noncomputable section
variable {n : ℕ}

def segment (n lo hi : ℕ) : Finset (Fin n) :=
  univ.filter (fun i => lo ≤ i.val ∧ i.val < hi)

@[simp] theorem mem_segment (i : Fin n) (lo hi : ℕ) :
    i∈segment n lo hi ↔ lo ≤ i.val ∧ i.val < hi := by simp [segment]

def safeIndex (i : Fin n) (v : ℕ) : Fin n :=
  if h : v<n then ⟨v,h⟩ else i

theorem safeIndex_val (i : Fin n) (v : ℕ) (h:v<n) : (safeIndex i v).val=v := by
  simp [safeIndex,h]

def segReflect (lo hi dest : ℕ) (i : Fin n) : Fin n :=
  safeIndex i (dest+(hi-1-i.val))

theorem segReflect_val (lo hi dest : ℕ) (hlo:lo≤hi)
    (hd:dest+(hi-lo)≤n) (i:Fin n) (hi':i∈segment n lo hi) :
    (segReflect lo hi dest i).val=dest+(hi-1-i.val) := by
  apply safeIndex_val
  rw [mem_segment] at hi'
  omega

theorem sum_reflect_segment {R : Type*} [AddCommMonoid R]
    (lo hi dest : ℕ) (hlo : lo≤hi) (hhi : hi≤n) (hd : dest+(hi-lo)≤n)
    (v : Fin n → R) :
    ∑ i ∈ segment n lo hi, v (segReflect lo hi dest i) =
      ∑ j ∈ segment n dest (dest+(hi-lo)), v j := by
  apply sum_bij (fun i _ => segReflect lo hi dest i)
  · intro i hi'
    rw [mem_segment,segReflect_val lo hi dest hlo hd i hi']
    rw [mem_segment] at hi'
    omega
  · intro i hi' j hj' he
    have h := congrArg Fin.val he
    rw [segReflect_val lo hi dest hlo hd i hi',segReflect_val lo hi dest hlo hd j hj'] at h
    rw [mem_segment] at hi' hj'
    apply Fin.ext
    omega
  · intro j hj
    have hv := (mem_segment j dest (dest+(hi-lo))).mp hj
    let i : Fin n := ⟨hi-1-(j.val-dest),by omega⟩
    have hi' : i∈segment n lo hi := by
      rw [mem_segment]
      change lo ≤ hi-1-(j.val-dest) ∧ hi-1-(j.val-dest) < hi
      omega
    refine ⟨i,hi',?_⟩
    apply Fin.ext
    rw [segReflect_val lo hi dest hlo hd i hi']
    dsimp [i]
    omega
  · intros
    rfl

theorem segment_union (a b c : ℕ) (hab:a≤b) (hbc:b≤c) :
    segment n a c = segment n a b ∪ segment n b c := by
  ext i
  simp only [mem_union,mem_segment]
  omega

theorem segment_disjoint (a b c : ℕ) : Disjoint (segment n a b) (segment n b c) := by
  apply disjoint_left.mpr
  intro i hi hj
  rw [mem_segment] at hi hj
  omega

theorem segment_card (lo hi : ℕ) (hlo:lo≤hi) (hhi:hi≤n) :
    (segment n lo hi).card=hi-lo := by
  have h : (segment n lo hi).card=(segment n 0 (hi-lo)).card := by
    simpa only [sum_const,nsmul_eq_mul,mul_one,zero_add,Nat.cast_id] using
      (sum_reflect_segment (n:=n) lo hi 0 hlo hhi (by omega) (fun _=> (1:ℕ)))
  rw [h]
  let e : Fin (hi-lo) ↪ Fin n := ⟨fun i => ⟨i.val,by have := i.isLt; omega⟩,by
    intro i j he
    apply Fin.ext
    exact congrArg (fun x : Fin n => x.val) he⟩
  have he : segment n 0 (hi-lo) = (Finset.univ : Finset (Fin (hi-lo))).map e := by
    ext i
    simp only [mem_segment,zero_le,true_and,mem_map,mem_univ,true_and]
    constructor
    · intro hi'
      exact ⟨⟨i.val,hi'⟩,Fin.ext rfl⟩
    · rintro ⟨j,hj⟩
      have hval := congrArg Fin.val hj
      change j.val=i.val at hval
      have := j.isLt
      omega
  rw [he,card_map,card_univ,Fintype.card_fin]

end
end Pancake
