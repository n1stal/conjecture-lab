module
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
@[expose] public section
namespace AbelianDichotomy
open scoped BigOperators
section
variable {A:Type*} [hA:AddCommGroup A]

def blockDelta (f:ℕ→A)(t n i:ℕ):A := f (t+(i+1)*n)-f (t+i*n)

def AddPower (f:ℕ→A) (m:ℕ) : Prop :=
  ∃ t n:ℕ, 0<n ∧ ∀ i j:Fin m, blockDelta f t n i.val=blockDelta f t n j.val

def AddAnti (f:ℕ→A) (k:ℕ) : Prop :=
  ∃ t n:ℕ, 0<n ∧ Function.Injective (fun i:Fin k => blockDelta f t n i.val)

def BoundedAddPower (f:ℕ→A)(m L:ℕ):Prop :=
  ∃ t n:ℕ,0<n ∧ t+m*n≤L ∧ ∀ i j:Fin m,blockDelta f t n i.val=blockDelta f t n j.val

def BoundedAddAnti (f:ℕ→A)(k L:ℕ):Prop :=
  ∃ t n:ℕ,0<n ∧ t+k*n≤L ∧ Function.Injective (fun i:Fin k=>blockDelta f t n i.val)
end

section
variable {α:Type*} [hDec:DecidableEq α]

def blockParikh (w:ℕ→α) (t n:ℕ) : α→ℕ :=
  fun a => ((Finset.range n).filter (fun j=>w (t+j)=a)).card

def AbelianPower (w:ℕ→α) (m:ℕ) : Prop :=
  ∃ t n:ℕ,0<n ∧ ∀i j:Fin m,
    blockParikh w (t+i.val*n) n = blockParikh w (t+j.val*n) n

def AbelianAntiPower (w:ℕ→α) (k:ℕ) : Prop :=
  ∃ t n:ℕ,0<n ∧ Function.Injective (fun i:Fin k=>blockParikh w (t+i.val*n) n)
end

section
variable {α:Type*} [hDec:DecidableEq α] {L:ℕ}

def finiteBlockParikh (w:Fin L→α) (t n:ℕ) : α→ℕ :=
  fun a => ((Finset.range n).filter fun j=>if h:t+j<L then w ⟨t+j,h⟩=a else False).card

def FiniteAbelianPower (w:Fin L→α) (m:ℕ) : Prop :=
  ∃ t n:ℕ,0<n ∧ t+m*n≤L ∧ ∀i j:Fin m,
    finiteBlockParikh w (t+i.val*n) n=finiteBlockParikh w (t+j.val*n) n

def FiniteAbelianAntiPower (w:Fin L→α) (k:ℕ) : Prop :=
  ∃ t n:ℕ,0<n ∧ t+k*n≤L ∧
    Function.Injective (fun i:Fin k=>finiteBlockParikh w (t+i.val*n) n)
end

theorem additive_power_antipower_dichotomy {A:Type*} [hA:AddCommGroup A](f:ℕ→A):
    (∀m,AddPower f m) ∨ (∀k,AddAnti f k) := by
  sorry

theorem abelian_power_antipower_dichotomy {α:Type*}[hDec:DecidableEq α](w:ℕ→α):
    (∀m,AbelianPower w m) ∨ (∀k,AbelianAntiPower w k) := by
  sorry

universe u
theorem additive_finite_threshold (m k:ℕ):
    ∃ L:ℕ,0<L ∧ ∀ (G:Type u)[_hG:AddCommGroup G](f:ℕ→G),
      BoundedAddPower f m L ∨ BoundedAddAnti f k L := by
  sorry

theorem abelian_finite_threshold (m k:ℕ) :
    ∃ L:ℕ,0<L ∧ ∀ (α:Type u)[_hDec:DecidableEq α](w:Fin L→α),
      FiniteAbelianPower w m ∨ FiniteAbelianAntiPower w k := by
  sorry
end AbelianDichotomy
