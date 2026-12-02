module

public import Pairing23
public import HilbertObstruction

@[expose] public section

namespace AbdallahMcDaniel
lemma literalGrade_iff (k : ℕ) (z : A23) :
    LiteralGrade k z ↔ z∈sourceGrade k :=
  (mem_sourceGrade k z).symm

lemma literalPrimitive_iff (d i : ℕ) (ℓ z : A23) :
    LiteralPrimitive d i ℓ z ↔ z∈sourcePrimitive d i ℓ := by
  rw [mem_sourcePrimitive]
  exact and_congr (literalGrade_iff i z) Iff.rfl

noncomputable def extendIntegral (d : ℕ) (integral : sourceGrade d ≃ₗ[ℚ] ℚ) :
    A23 → ℚ := by
  classical
  exact fun z => if h : z∈sourceGrade d then integral ⟨z,h⟩ else 0

/-- Every valid source orientation extends to a literal-model orientation
function, preserving both the odd-kernel and even-positivity conditions. -/
theorem source_HRR_implies_literal (d : ℕ) (integral : sourceGrade d ≃ₗ[ℚ] ℚ)
    (ℓ : A23) (hℓ : ℓ∈sourceGrade 1)
    (h : SourceComplexHRR d integral ℓ hℓ) :
    LiteralComplexHRR d (extendIntegral d integral) ℓ := by
  intro i hi
  refine ⟨?_,?_⟩
  · intro ho z hz
    have hmem := (literalPrimitive_iff d i ℓ z).mp hz
    rw [(h i hi).1 ho,Submodule.mem_bot] at hmem
    exact hmem
  · intro he z hz hn
    have hpr := (literalPrimitive_iff d i ℓ z).mp hz
    have hm := source_pairing_mem d ℓ hℓ i hi z hpr
    rw [extendIntegral,dif_pos hm]
    exact (h i hi).2 he z hpr hn

#print axioms source_HRR_implies_literal

/-- Counterexample to the universal complex-HRR clause. No orientation
or choice of Lefschetz linear form can work in the actual A(2,3). -/
theorem complex_HRR_counterexample :
    ¬∃ (integral : A23 → ℚ) (ℓ : A23), LiteralGrade 1 ℓ ∧
      LiteralComplexHRR 6 integral ℓ := by
  rintro ⟨integral,ℓ,hℓ,hHRR⟩
  have hℓ' : ℓ ∈ sourceGrade 1 := (mem_sourceGrade 1 ℓ).mpr hℓ
  have hp : LiteralPrimitive 6 3 ℓ witness := by
    refine ⟨(mem_sourceGrade 3 witness).mp source_witness_degree,?_⟩
    simpa using source_linear_kills_witness hℓ'
  exact witness_nonzero ((hHRR 3 (by decide)).1 (by decide) witness hp)
#print axioms complex_HRR_counterexample
end AbdallahMcDaniel
