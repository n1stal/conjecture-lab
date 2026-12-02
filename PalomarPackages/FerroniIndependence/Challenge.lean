module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Sym.NatCard
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
@[expose] public section
open Finset Polynomial
namespace FerroniIndependence

abbrev Ground (a b c : ℕ) := Fin a ⊕ Fin b ⊕ Fin c

def K (D q j : ℕ) : ℕ := (q+D-j).choose D


def cls {a b c:ℕ} : Ground a b c → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

def rankTwoIndep {a b c:ℕ} (I : Finset (Ground a b c)) : Prop :=
    I.card≤2 ∧ (I.image cls).card=I.card

theorem rankTwoIndep_empty (a b c:ℕ) : rankTwoIndep (∅:Finset (Ground a b c)) := by simp [rankTwoIndep]

theorem rankTwoIndep_subset {a b c:ℕ} {I J:Finset (Ground a b c)} (hJ:rankTwoIndep J) (hIJ:I⊆J) :
    rankTwoIndep I := by
  exact ⟨(card_le_card hIJ).trans hJ.1,card_image_of_injOn ((card_image_iff.mp hJ.2).mono hIJ)⟩

theorem rankTwoIndep_augment {a b c:ℕ} {I J:Finset (Ground a b c)}
    (hI:rankTwoIndep I) (hJ:rankTwoIndep J) (hcard:I.card<J.card) :
    ∃ e∈J,e∉I ∧ rankTwoIndep (insert e I) := by
  have hlt : (I.image cls).card<(J.image cls).card := by rw [hI.2,hJ.2]; exact hcard
  obtain ⟨v,hvJ,hvI⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨e,heJ,rfl⟩ := mem_image.mp hvJ
  have heI : e∉I := fun h => hvI (mem_image.mpr ⟨e,h,rfl⟩)
  refine ⟨e,heJ,heI,?_,?_⟩
  · rw [card_insert_of_notMem heI]; have := hJ.1; omega
  · rw [image_insert,card_insert_of_notMem hvI,card_insert_of_notMem heI,hI.2]

noncomputable def rankTwoMatroid (a b c:ℕ) : Matroid (Ground a b c) :=
    (IndepMatroid.ofFinset Set.univ rankTwoIndep (rankTwoIndep_empty a b c)
      (fun _ _ => rankTwoIndep_subset) (fun _ _ => rankTwoIndep_augment)
      (by intro; simp)).matroid

theorem rankTwoMatroid_indep (a b c:ℕ) (I:Finset (Ground a b c)) :
    (rankTwoMatroid a b c).Indep I ↔ rankTwoIndep I := by
  unfold rankTwoMatroid
  change (IndepMatroid.ofFinset Set.univ rankTwoIndep (rankTwoIndep_empty a b c)
      (fun _ _ => rankTwoIndep_subset) (fun _ _ => rankTwoIndep_augment)
      (by intro; simp)).Indep I ↔ rankTwoIndep I
  apply IndepMatroid.ofFinset_indep


/-- The integer points of the dilated independence polytope of a full-ground
finite matroid, in its usual rank-inequality description. We express the rank
bound by an independent subset of the given set, since the rank is the maximal
such cardinality. -/
def MatroidLattice {α:Type} [Fintype α] [DecidableEq α] (M : Matroid α) (q:ℕ) :=
    { f : α→ℕ // ∀ S : Finset α, ∃ I⊆S, M.Indep I ∧ (∑ i∈S,f i)≤q*I.card }


/-- Ehrhart series numerator for the literal finite matroid independence polytope.
The denominator is (1-t)^(card ground+1). -/
def IsMatroidEhrhartNumerator {α:Type} [Fintype α] [DecidableEq α] (M : Matroid α) (p : ℝ[X]) : Prop :=
  ∀ q:ℕ, (Nat.card (MatroidLattice M q):ℝ) =
    ∑ j ∈ range (p.natDegree+1), p.coeff j*(K (Fintype.card α) q j:ℝ)


/-- The remaining independence-polytope branch of Ferroni's thesis Conjecture 5.1.2
fails for the loopless rank-two matroid with parallel class sizes (3,561,600).
The earlier base-polytope disproof of Fu is distinct. -/
theorem ferroni_independence_counterexample :
    ∃ p:ℝ[X], IsMatroidEhrhartNumerator (rankTwoMatroid 3 561 600) p ∧
      ∃ z:ℂ, (p.map Complex.ofRealHom).IsRoot z ∧ z.im ≠ 0 := by sorry

theorem ferroni_independence_all_numerators (p : ℝ[X])
    (hp : IsMatroidEhrhartNumerator (rankTwoMatroid 3 561 600) p) :
    ∃ z:ℂ, (p.map Complex.ofRealHom).IsRoot z ∧ z.im ≠ 0 := by sorry

end FerroniIndependence
