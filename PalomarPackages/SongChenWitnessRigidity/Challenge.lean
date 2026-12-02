module
public import ModelDefs
@[expose] public section
open Matrix Finset Complex
open scoped BigOperators ComplexConjugate ComplexOrder
namespace SongChen
noncomputable section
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
