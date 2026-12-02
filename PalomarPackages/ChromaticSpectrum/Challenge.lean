module
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Data.Nat.Find
@[expose] public section
namespace ChromaticSpectrum

def ProperColor {V : Type*} (G : SimpleGraph V) (q : ℕ) :=
  {c : V → Fin q // ∀ u v, G.Adj u v → c u ≠ c v}

def IsChromatic {V : Type*} (G : SimpleGraph V) (P : Polynomial ℝ) : Prop :=
  ∀ q : ℕ, P.eval (q:ℝ) = (Nat.card (ProperColor G q):ℝ)

def spectrum (n d : ℕ) : Set ℝ :=
  {x | ∃ G : SimpleGraph (Fin n), ∃ P : Polynomial ℝ, IsChromatic G P ∧ P.eval (-(d:ℝ))=x}

noncomputable def spectrumCard (n d : ℕ) : ℕ := Nat.card ↥(spectrum n d)

theorem miyazaki_pohoata_zheng_conjecture_6_1 (A : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n → A^n≤spectrumCard n 1 := by sorry

theorem fixed_negative_integer_superexponential (d : ℕ) (hd : 1≤d) (A : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n → A^n≤spectrumCard n d := by sorry

theorem fixed_negative_integer_quantitative (d : ℕ) (hd : 1≤d) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n → n^n≤(spectrumCard n d)^240 := by sorry

end ChromaticSpectrum
