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

noncomputable def symHomogeneous (k : ℕ) : Submodule ℚ Sym :=
  (MvPolynomial.homogeneousSubmodule (Fin 3) ℚ k).comap
    (MvPolynomial.symmetricSubalgebra (Fin 3) ℚ).val.toLinearMap

noncomputable def sourceGrade (k : ℕ) : Submodule ℚ A23 :=
  (symHomogeneous k).map (Ideal.Quotient.mkₐ ℚ I).toLinearMap

lemma mem_sourceGrade (k : ℕ) (z : A23) :
    z ∈ sourceGrade k ↔ ∃ p : Sym, (p.1 : Ambient).IsHomogeneous k ∧ Ideal.Quotient.mk I p=z := by
  rfl

lemma sourceGrade_mul {a b : ℕ} {x y : A23}
    (hx : x∈sourceGrade a) (hy : y∈sourceGrade b) : x*y∈sourceGrade (a+b) := by
  obtain ⟨p,hp,rfl⟩:=(mem_sourceGrade a x).mp hx
  obtain ⟨q,hq,rfl⟩:=(mem_sourceGrade b y).mp hy
  exact (mem_sourceGrade _ _).mpr ⟨p*q,hp.mul hq,map_mul _ _ _⟩

lemma sourceGrade_pow {a : ℕ} {x : A23} (hx : x∈sourceGrade a) (k : ℕ) :
    x^k∈sourceGrade (a*k) := by
  obtain ⟨p,hp,rfl⟩:=(mem_sourceGrade a x).mp hx
  exact (mem_sourceGrade _ _).mpr ⟨p^k,hp.pow k,map_pow _ _ _⟩

/-- Literal kernel condition from source §2.2, as a subspace of actual A. -/
noncomputable def sourcePrimitive (d i : ℕ) (ℓ : A23) : Submodule ℚ A23 :=
  sourceGrade i ⊓ LinearMap.ker (LinearMap.mulLeft ℚ (ℓ^(d-2*i+1)))

lemma mem_sourcePrimitive (d i : ℕ) (ℓ z : A23) :
    z∈sourcePrimitive d i ℓ ↔ z∈sourceGrade i ∧ ℓ^(d-2*i+1)*z=0 := by
  rfl

lemma primitive_pairing_degree (d i : ℕ) (hi : i≤d/2) (ℓ α : A23)
    (hℓ : ℓ∈sourceGrade 1) (hα : α∈sourceGrade i) :
    ℓ^(d-2*i)*α^2 ∈ sourceGrade d := by
  have hp := sourceGrade_pow hℓ (d-2*i)
  have hq := sourceGrade_pow hα 2
  have hh := sourceGrade_mul hp hq
  have hd : 1*(d-2*i)+i*2=d := by omega
  rwa [hd] at hh

theorem source_pairing_mem (d : ℕ) (ℓ : A23) (hℓ : ℓ ∈ sourceGrade 1)
    (i : ℕ) (hi : i ≤ d/2) (α : A23) (hα : α ∈ sourcePrimitive d i ℓ) :
    ℓ^(d-2*i)*α^2 ∈ sourceGrade d :=
  primitive_pairing_degree d i hi ℓ α hℓ (mem_sourcePrimitive _ _ _ _ |>.mp hα).1

/-- Exact complex HRR convention of Abdallah--McDaniel §2.2:
odd primitive subspaces vanish, even primitive forms have sign (-1)^(i/2).
The orientation is a linear isomorphism of the top graded piece with ℚ. -/
def SourceComplexHRR (d : ℕ) (integral : sourceGrade d ≃ₗ[ℚ] ℚ) (ℓ : A23)
    (hℓ : ℓ∈sourceGrade 1) : Prop :=
  ∀ i : ℕ, ∀ hi : i≤d/2,
    (Odd i → sourcePrimitive d i ℓ=⊥) ∧
    (Even i → ∀ α : A23, ∀ hα : α∈sourcePrimitive d i ℓ, α≠0 →
      (-1:ℚ)^(i/2) * integral ⟨ℓ^(d-2*i)*α^2,
       source_pairing_mem d ℓ hℓ i hi α hα⟩>0)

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

end AbdallahMcDaniel
