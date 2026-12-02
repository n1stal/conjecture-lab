module
public import Mathlib.Order.Extension.Linear
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Order.Preorder.Finite
@[expose] public section
namespace CPP
open Finset
universe u
section
variable {V : Type u} [hF:Fintype V] [hP:PartialOrder V]

noncomputable def maps (t:ℕ) : Finset (V→Fin t) := by
  classical exact univ.filter Monotone

noncomputable def omega (t:ℕ) : ℕ := (maps (V:=V) t).card

end
section
variable {V:Type u} [hF:Fintype V] [hE:DecidableEq V] [hP:PartialOrder V]

noncomputable def principalSize (S:Finset V) (x:V) : ℕ := by
  classical exact (S.filter (fun y=>x≤y)).card

noncomputable def maxVertices : Finset V := by
  classical exact univ.filter (fun x=>∀ y:V,x≤y→x=y)

noncomputable def nonmaxVertices : Finset V := by
  classical exact univ.filter (fun x=>¬∀ y:V,x≤y→x=y)


/-- The unconditional version of Chan--Pak--Panova, Theorem 4.13, equation (4.16). -/
theorem sharpened_bw_exact (t:ℕ) :
    (t:ℚ)^(maxVertices (V:=V)).card *
      (∏ x∈nonmaxVertices (V:=V),((t:ℚ)/(principalSize univ x)+1/2))
      ≤(omega (V:=V) t:ℚ) := by sorry

end
end CPP
