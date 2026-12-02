module
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.ZMod.Basic
@[expose] public section
open Finset
open scoped BigOperators
namespace ChainChar
variable {E : Type*} [hF : Fintype E] [hD : DecidableEq E]
noncomputable def rk (M : Matroid E) (A : Finset E) : ℕ := (M.eRk (↑A : Set E)).toNat
noncomputable def chainPolynomial (M : Matroid E) : Polynomial ℤ :=
  ∑ B : Finset E, ∑ A ∈ B.powerset, Polynomial.C ((-1 : ℤ)^(A.card+B.card)) * Polynomial.X^(2*(M.eRank.toNat) - rk M A - rk M B)
noncomputable def chainCoeff (M : Matroid E) (j : ℕ) : ℤ := (chainPolynomial M).coeff j
end ChainChar
namespace ChainChar
abbrev q : ℕ := 1019
abbrev F := ZMod q
abbrev K := F × F
abbrev V := K × K
abbrev E := V ⊕ K

theorem lazzaro_wakefield_weiss_conj47_false : ∃ M:Matroid E, M.E=Set.univ ∧ M.eRank.toNat=4 ∧
    chainCoeff M 2 ^ 2 < chainCoeff M 1 * chainCoeff M 3 := by
  sorry
end ChainChar
