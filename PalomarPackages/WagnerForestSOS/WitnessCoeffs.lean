module
public import FastWitness

@[expose] public section
namespace Wagner
open Finset
open scoped BigOperators

def leftMask (o d:ℕ) : ℤ :=
  ((submasks 12 o).map fun a =>
    forestFast (a|||d|||1024)*forestFast ((o^^^a)|||d|||2048)-
      forestFast (a|||d)*forestFast ((o^^^a)|||d|||3072)).sum

theorem submask_subset {a o:ℕ}(h:a∈submasks 12 o) : maskSet a⊆maskSet o :=
  (subset_mask_iff a o).mpr ((submask_bits 12 o a).mp h).2

theorem coeffL_fast (o d:ℕ) :
    coeffL witnessCycle we wf (maskSet o) (maskSet d)=leftMask o d := by
  unfold coeffL leftMask
  rw [mask_sum_subsets]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  rw [←mask_xor_diff _ _ (submask_subset ha),←maskSet_or,←maskSet_or]
  simp_rw [show ∀A:Finset (Fin 12),insert we A=A∪maskSet 1024 by intro A;rw [maskSet_we];ext i;simp]
  simp_rw [show ∀A:Finset (Fin 12),insert wf A=A∪maskSet 2048 by intro A;rw [maskSet_wf];ext i;simp]
  simp_rw [←maskSet_or]
  simp only [forest_fast_eq]
  rw [show ((o^^^a)|||d|||2048|||1024) = ((o^^^a)|||d|||3072) by
    apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_or];
    have h: (1024:ℕ)|||2048=3072 := by decide
    have hb:=congrArg (fun x:ℕ=>x.testBit i) h
    rw [Nat.testBit_or] at hb
    rw [←hb]
    cases (o^^^a).testBit i <;> cases d.testBit i <;> cases (2048:ℕ).testBit i <;>
      cases (1024:ℕ).testBit i <;> rfl]

def maskSign (c:Finset (Fin 12)→Finset (Fin 12)→ℤ) (a s:ℕ) : ℤ :=
  match cycleFast a s with
  | none => 0
  | some j => c (maskSet s) (maskSet j)

theorem sum_avalue_fast (c:Finset (Fin 12)→Finset (Fin 12)→ℤ)
    (a s:ℕ)(ha:a<1024)(hs:s<1024):
    ∑ C:Finset (Fin 12),avalue witnessCycle we wf c (maskSet s) (maskSet a) C =
      maskSign c a s := by
  unfold maskSign
  cases hh:cycleFast a s with
  | none =>
    apply Finset.sum_eq_zero
    intro C _
    have hn : ¬ aCycle witnessCycle we wf (maskSet s) (maskSet a) C := by
      rw [cycle_fast_iff a s ha hs,hh]
      simp
    simp [avalue,hn]
  | some j =>
    rw [Finset.sum_eq_single (maskSet j)]
    · have hj : aCycle witnessCycle we wf (maskSet s) (maskSet a) (maskSet j) :=
        (cycle_fast_iff a s ha hs _).mpr ⟨j,hh,rfl⟩
      simp [avalue,hj]
    · intro C _ hC
      have hn : ¬ aCycle witnessCycle we wf (maskSet s) (maskSet a) C := by
        rw [cycle_fast_iff a s ha hs,hh]
        rintro ⟨k,hk,hke⟩
        simp only [Option.some.injEq] at hk
        subst k
        exact hC hke.symm
      simp [avalue,hn]
    · simp

end Wagner
