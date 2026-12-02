module
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Rank
@[expose] public section
open Matrix Finset Complex
open scoped BigOperators ComplexConjugate ComplexOrder
namespace SongChen
noncomputable section
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def quad (A : Matrix α α ℂ) (z : α → ℂ) : ℂ := ∑ i, ∑ j, conj (z i) * A i j * z j

def BP (H : Matrix (α × β) (α × β) ℂ) : Prop :=
  ∀ z : α → ℂ, ∀ y : β → ℂ, 0 ≤ (quad H (fun p => z p.1 * y p.2)).re

def norm2 (u : α → ℂ) : ℝ := ∑ i, Complex.normSq (u i)

def ip (u v : α → ℂ) : ℂ := star u ⬝ᵥ v

def tensorVec (x y : α → ℂ) : α × α → ℂ := fun p => x p.1*y p.2

def SchmidtBound (P : Matrix (α × α) (α × α) ℂ) : Prop :=
  ∀ v : α × α → ℂ, P *ᵥ v=v → ∀ x y : α → ℂ,
    2*Complex.normSq (ip v (tensorVec x y)) ≤ norm2 v * norm2 x * norm2 y

def localAntisymProjection (U : Matrix α α ℂ) : Matrix (α × α) (α × α) ℂ :=
  fun p q => ((if p=q then 1 else 0) - U p.2 q.1 * conj (U q.2 p.1))/2

def partialTranspose (W : Matrix (α × α) (α × α) ℂ) : Matrix (α × α) (α × α) ℂ :=
  fun p q => W (q.1,p.2) (p.1,q.2)

def decomposable (W : Matrix (α × α) (α × α) ℂ) : Prop :=
  ∃ A B : Matrix (α × α) (α × α) ℂ, A.PosSemidef ∧ B.PosSemidef ∧ W=A+partialTranspose B

def negMass (W : Matrix (α × α) (α × α) ℂ) (hW : W.IsHermitian) : ℝ :=
  ∑ i, max 0 (-hW.eigenvalues i)

def UnitSchmidtBound (P : Matrix (α × α) (α × α) ℂ) : Prop :=
  ∀ v : α × α → ℂ, P *ᵥ v=v → norm2 v=1 → ∀ x y : α → ℂ,
    norm2 x=1 → norm2 y=1 → Complex.normSq (ip v (tensorVec x y)) ≤ 1/2

def tensorSwap : Matrix (α×α) (α×α) ℂ := fun p q => if p.1=q.2 ∧ p.2=q.1 then 1 else 0

def localBob (U : Matrix α α ℂ) : Matrix (α×α) (α×α) ℂ := fun p q => if p.1=q.1 then U p.2 q.2 else 0


theorem conjecture12 (m : ℕ) (hm : 0<m)
    (W : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ) (hW : W.IsHermitian)
    (ht : trace W=1) (hp : BP W) (hnd : ¬decomposable W) : negMass W hW≠((m : ℝ)-1)/2 := by
  sorry

theorem conjecture13_subspace (m : ℕ) (P : Matrix (Fin m×Fin m) (Fin m×Fin m) ℂ)
    (hh : P.IsHermitian) (hid : P*P=P) (hr : 2*P.rank=m*(m-1))
    (hs : UnitSchmidtBound P) :
    ∃ U : Matrix (Fin m) (Fin m) ℂ, Uᴴ*U=1 ∧ U*Uᴴ=1 ∧
      ∀ v : Fin m×Fin m→ℂ, P *ᵥ v=v ↔
        ∃ z : Fin m×Fin m→ℂ, tensorSwap *ᵥ z=-z ∧ v=localBob U *ᵥ z := by
  sorry

end
end SongChen
