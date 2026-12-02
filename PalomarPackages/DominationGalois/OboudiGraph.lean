module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.NormNum

@[expose] public section

set_option linter.unusedSectionVars false
namespace Oboudi
open Finset Polynomial
variable {V : Type*} [hF : Fintype V] [hE : DecidableEq V] (G : SimpleGraph V) [hA : DecidableRel G.Adj]
def Dom (S : Finset V) : Prop := ∀ v, v∈S ∨ ∃ w∈S, G.Adj v w
instance decidableDom (S : Finset V) : Decidable (Dom G S) := by unfold Dom; infer_instance
def domSets : Finset (Finset V) := Finset.univ.powerset.filter (Dom G)
def d (k : ℕ) : ℕ := ((domSets G).filter (fun S=>S.card=k)).card
noncomputable def D : Polynomial ℤ := ∑ S∈domSets G, X^S.card

theorem mem_domSets {S:Finset V} : S∈domSets G ↔ Dom G S := by simp [domSets]

theorem coeff_D (k : ℕ) : (D G).coeff k=(d G k:ℤ) := by
 simp [D,d,Polynomial.coeff_X_pow,Finset.sum_boole,eq_comm]

theorem dom_univ : Dom G Finset.univ := by
 intro v; exact Or.inl (Finset.mem_univ v)

theorem dom_mono {S T : Finset V} (h:Dom G S) (hst:S⊆T) : Dom G T := by
 intro v
 rcases h v with hv|⟨w,hw,ha⟩
 · exact Or.inl (hst hv)
 · exact Or.inr ⟨w,hst hw,ha⟩

theorem d_eq_filter (k:ℕ) : d G k=((Finset.univ.powersetCard k).filter (Dom G)).card := by
 unfold d domSets
 congr 1
 ext S
 simp [Finset.mem_powersetCard,and_comm]

end Oboudi

