module
public import WagnerMask
public import MaskSubsets
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
namespace Wagner
open Finset
open scoped BigOperators

theorem subset_mask_iff (a m:ℕ) :
    maskSet a ⊆ maskSet m ↔ ∀ i<12,a.testBit i=true→m.testBit i=true := by
  constructor
  · intro h i hi hbit
    exact (maskSet_mem _ ⟨i,hi⟩).mp (h ((maskSet_mem _ _).mpr hbit))
  · intro h i hi
    exact (maskSet_mem _ _).mpr (h _ i.isLt ((maskSet_mem _ _).mp hi))

theorem mask_xor_diff (a b:ℕ)(h:maskSet b⊆maskSet a) :
    maskSet (a^^^b)=maskSet a\maskSet b := by
  ext i
  have h := @h i
  simp only [mem_sdiff,maskSet_mem,Nat.testBit_xor] at *
  cases ha:a.testBit i.val <;> cases hb:b.testBit i.val <;> simp_all

theorem mask_subset_bits {a b:ℕ}(ha:a<4096) :
    maskSet a⊆maskSet b ↔ a&&&b=a := by
  constructor
  · intro h
    change a < 2^12 at ha
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi:i<12
    · have h' := (subset_mask_iff a b).mp h i hi
      cases hbit:a.testBit i <;> simp_all
    · have hf := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha
          (Nat.pow_le_pow_right (by decide) (show 12≤i by omega)))
      simp [hf]
  · intro h
    apply (subset_mask_iff a b).mpr
    intro i hi hai
    have hh := congrArg (fun x:ℕ=>x.testBit i) h
    simpa [Nat.testBit_and,hai] using hh

theorem mask_sum_subsets {M:Type*}[AddCommMonoid M] (m:ℕ)
    (g:Finset (Fin 12)→M) :
    ∑ A∈(maskSet m).powerset,g A =
      ((submasks 12 m).map (fun a=>g (maskSet a))).sum := by
  let L := submasks 12 m
  have hI : Set.InjOn maskSet (↑L.toFinset:Set ℕ) := by
    intro a ha b hb hab
    exact maskSet_inj (submask_bound 12 m a (List.mem_toFinset.mp ha))
      (submask_bound 12 m b (List.mem_toFinset.mp hb)) hab
  have hImage : L.toFinset.image maskSet = (maskSet m).powerset := by
    ext A
    simp only [mem_image,List.mem_toFinset,mem_powerset]
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact (subset_mask_iff a m).mpr ((submask_bits 12 m a).mp ha).2
    · intro hA
      obtain ⟨a,ha,rfl⟩ := maskSet_surj A
      exact ⟨a,(submask_bits 12 m a).mpr ⟨ha,(subset_mask_iff a m).mp hA⟩,rfl⟩
  rw [←hImage,Finset.sum_image hI]
  exact List.sum_toFinset _ (submasks_nodup 12 m)

end Wagner
