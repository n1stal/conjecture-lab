module
public import Mathlib.Order.Basic
public import Mathlib.Data.List.DropRight
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.List.InsertIdx
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
@[expose] public section
open Finset
namespace LER
set_option linter.unusedSectionVars false
section
universe v
variable {V:Type v} [hP:PartialOrder V] [hE:DecidableEq V] [hR:DecidableRel (fun a b:V=>a≤b)]

def incomp (u v:V):Prop:= ¬u≤v ∧ ¬v≤u
instance decidableIncomp : DecidableRel (incomp (V:=V)) := fun u v=>inferInstanceAs (Decidable (¬u≤v ∧ ¬v≤u))

noncomputable def extensions (S:Finset V):Finset (List V) :=
  S.toList.permutations.toFinset.filter (fun l=>l.Pairwise (fun x y=>¬y≤x))

noncomputable def extensionCount (S:Finset V):ℕ := (extensions S).card

end
universe u
theorem chan_pak_sharp (c:ℕ) (hc:0<c) :
    (∀ (V:Type u) [_hF:Fintype V] [_hP:PartialOrder V] [_hE:DecidableEq V]
      [_hR:DecidableRel (fun a b:V=>a≤b)] (v:V),
      c * extensionCount (univ:Finset V) =
      (c+1) * extensionCount ((univ:Finset V).erase v) → c+1≤Fintype.card V) ∧
    (∃ (V:Type) (hF:Fintype V) (hP:PartialOrder V) (hE:DecidableEq V)
      (hR:DecidableRel (fun a b:V=>@LE.le V hP.toLE a b)) (v:V),
      @Fintype.card V hF=c+1 ∧
      @extensionCount V hP hE hR (@Finset.univ V hF)=c+1 ∧
      @extensionCount V hP hE hR (@Finset.erase V hE (@Finset.univ V hF) v)=c) := by sorry

theorem chan_pak_unrestricted_false (C:ℝ) (hC:0≤C) :
    ∃ c:ℕ, 0<c ∧
      ∀ (V:Type u) [_hF:Fintype V] [_hP:PartialOrder V] [_hE:DecidableEq V]
      [_hR:DecidableRel (fun a b:V=>a≤b)] (v:V),
      c*extensionCount (univ:Finset V)=(c+1)*extensionCount ((univ:Finset V).erase v) →
      ((c:ℝ)+1)/c+C*Real.log ((c:ℝ)+1)*Real.log (Real.log ((c:ℝ)+1)) < (Fintype.card V:ℝ) := by sorry
end LER
