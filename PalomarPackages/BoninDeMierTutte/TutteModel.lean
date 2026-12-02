module
public import BoninModel
public import Mathlib.Algebra.MvPolynomial.Basic
@[expose] public section
namespace BoninTutte
open Matroid
noncomputable section

def tuttePolynomial {n:ℕ} (M:Matroid (Fin n)) : MvPolynomial (Fin 2) ℤ :=
  ∑ B:Finset (Fin n),
    (MvPolynomial.X 0-1)^(M.eRank.toNat-(M.eRk (B:Set (Fin n))).toNat) *
      (MvPolynomial.X 1-1)^(B.card-(M.eRk (B:Set (Fin n))).toNat)

end
end BoninTutte
