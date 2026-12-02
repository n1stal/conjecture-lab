module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

namespace AbdallahMcDaniel

open MvPolynomial Finset
open scoped BigOperators DualNumber

abbrev Sym := MvPolynomial.symmetricSubalgebra (Fin 3) ℚ
abbrev Ambient := MvPolynomial (Fin 3) ℚ

-- Name the proof-valued instances explicitly, avoiding compiler-generated
-- auxiliary lemma names in the canonical model's declaration expressions.
instance (priority := 2000) symAddClass : AddSubgroupClass (Subalgebra ℚ Ambient) Ambient :=
  inferInstance
instance (priority := 2000) symMonoidClass : SubmonoidClass (Subalgebra ℚ Ambient) Ambient :=
  inferInstance
instance (priority := 2000) symAddMonoidClass : AddSubmonoidClass (Subalgebra ℚ Ambient) Ambient :=
  inferInstance
instance (priority := 2000) threeNonzero : NeZero (3 : ℕ) := ⟨by decide⟩
instance (priority := 2000) twoAtLeastTwo : (2 : ℕ).AtLeastTwo := inferInstance

theorem E_isSymmetric (i : Fin 3) :
    (MvPolynomial.esymm (Fin 3) ℚ (i.val+1)).IsSymmetric :=
  MvPolynomial.esymm_isSymmetric _ _ _

noncomputable def E (i : Fin 3) : Sym :=
  ⟨MvPolynomial.esymm (Fin 3) ℚ (i.val+1), E_isSymmetric i⟩

noncomputable def gen : Fin 3 → Sym :=
  ![(E 0)^2-2*(E 1), (E 1)^2-2*(E 0)*(E 2), (E 2)^2]

noncomputable def I : Ideal Sym := Ideal.span (Set.range gen)
instance (priority := 2000) sourceIdealTwoSided : I.IsTwoSided := inferInstance
abbrev A23 := Sym ⧸ I
instance (priority := 2000) sourceScalarTower : IsScalarTower ℚ Sym Sym := inferInstance
instance (priority := 2000) sourceIdSurjective : RingHomSurjective (RingHom.id ℚ) :=
  inferInstance
instance (priority := 2000) sourceSmulComm : SMulCommClass ℚ A23 A23 := inferInstance

noncomputable def e (i : Fin 3) : A23 := Ideal.Quotient.mk I (E i)

/-- Literal grade membership in the actual homogeneous quotient. -/
def LiteralGrade (k : ℕ) (z : A23) : Prop :=
  ∃ p : Sym, (p.1 : Ambient).IsHomogeneous k ∧ Ideal.Quotient.mk I p = z

/-- Literal kernel of the primitive map, as a predicate. -/
def LiteralPrimitive (d i : ℕ) (ℓ z : A23) : Prop :=
  LiteralGrade i z ∧ ℓ^(d-2*i+1)*z = 0

/-- The source complex-HRR definition, allowing any function extending an
orientation on the top grade. The actual top grade and its orientation are
proved independently in the solution. Quantifying over all functions is
stronger than quantifying over valid orientations. -/
def LiteralComplexHRR (d : ℕ) (integral : A23 → ℚ) (ℓ : A23) : Prop :=
  ∀ i : ℕ, i≤d/2 →
    (Odd i → ∀ z : A23, LiteralPrimitive d i ℓ z → z=0) ∧
    (Even i → ∀ z : A23, LiteralPrimitive d i ℓ z → z≠0 →
      (-1:ℚ)^(i/2)*integral (ℓ^(d-2*i)*z^2)>0)

/-- Counterexample to the universal complex-HRR clause. No orientation
or choice of Lefschetz linear form can work in the actual A(2,3). -/
theorem complex_HRR_counterexample :
    ¬∃ (integral : A23 → ℚ) (ℓ : A23), LiteralGrade 1 ℓ ∧
      LiteralComplexHRR 6 integral ℓ := by
  sorry
end AbdallahMcDaniel
