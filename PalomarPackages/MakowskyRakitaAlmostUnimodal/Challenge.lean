module
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Sym.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.SpecificLimits.Normed
@[expose] public section
namespace RandomIndependent
open Finset Filter
open scoped BigOperators Topology
noncomputable section
variable {V : Type*} [DecidableEq V]
variable [Fintype V]
def indepCount (G : SimpleGraph V) (k : ℕ) : ℕ := by
  classical
  exact (G.indepSetFinset k).card

def Unimodal (G : SimpleGraph V) : Prop :=
  ∃ m : ℕ, m ≤ Fintype.card V ∧
    (∀ k<m, indepCount G k ≤ indepCount G (k+1)) ∧
    (∀ k, m≤k → k<Fintype.card V → indepCount G (k+1) ≤ indepCount G k)

def prob (Ω : Type*) [Fintype Ω] (P : Ω→Prop) : ℝ :=
  (Nat.card {x : Ω // P x}:ℝ)/Fintype.card Ω

def qBound (r:ℕ):ℝ:=49*(r:ℝ)^2/(2:ℝ)^r

def badBound (r:ℕ):ℝ:=200*(7*(r:ℝ)+1)*(qBound r)^2+1/(2:ℝ)^r

theorem explicit_bad_probability (n r:ℕ) (hr:50 ≤ r)
    (hn:2^(5*r) ≤ n) (hn':n<2^(5*r+5)) (hhalf:qBound r ≤ 1/2) :
    prob (SimpleGraph (Fin n)) (fun G=>¬Unimodal G) ≤ badBound r := by sorry

theorem makowsky_rakita_almost_unimodal :
    Tendsto (fun n:ℕ=>prob (SimpleGraph (Fin n)) (fun G=>Unimodal G)) atTop (𝓝 1) := by sorry

end
end RandomIndependent
