module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
namespace DezaErdosFrankl1978

/-- Uniformity of an actual finite set family. -/
def Uniform {α : Type*} (k : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, A.card = k

/-- The q=2 instance of the literal local-pair property of DEF 1978
Theorem 8: every three distinct rows have an allowed pair intersection. -/
def TripleGood {α : Type*} [DecidableEq α] (L : Finset ℕ)
    (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A ≠ B → A ≠ C → B ≠ C →
    (A ∩ B).card ∈ L ∨ (A ∩ C).card ∈ L ∨ (B ∩ C).card ∈ L

/-- All positive even intersection sizes below the uniform rank 2r+2. -/
def allowedEven (r : ℕ) : Finset ℕ :=
  (Finset.range (r+1)).filter (fun j => 0<j) |>.image (fun j => 2*j)

theorem mem_allowedEven_iff {r k : ℕ} :
    k ∈ allowedEven r ↔ 2≤k ∧ k≤2*r ∧ k%2=0 := by
  simp only [allowedEven, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨j,⟨hjr,hj⟩,rfl⟩
    omega
  · intro h
    refine ⟨k/2,⟨by omega,by omega⟩,by omega⟩

@[simp] theorem allowedEven_one : allowedEven 1 = {2} := by decide

end DezaErdosFrankl1978
