module
public import Mathlib.FieldTheory.Finite.Extension
@[expose] public section
namespace PureMulti
open Module
noncomputable section
set_option linter.style.haveILetI false
universe u

theorem np_exact_extension (F:Type u) [Field F] [Finite F] (m:ℕ) (hm:0<m) :
    ∃ (L:Type) (hL:Field L), letI : Field L:=hL
    ∃ (_hA:Algebra F L) (_hD:FiniteDimensional F L), finrank F L=m := by
  let : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  let : NeZero m := ⟨ne_of_gt hm⟩
  let L := FiniteField.Extension F (ringChar F) m
  exact ⟨L,inferInstance,inferInstance,inferInstance,FiniteField.finrank_extension F (ringChar F) m⟩

#print axioms np_exact_extension
end
end PureMulti
