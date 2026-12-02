module
public import CutExpansion
public import FinalAssembly
public import OrderFidelity
@[expose] public section
namespace JiangPolyanskii

/-- Jiang–Polyanskii Conjecture C (arXiv:1708.02317v3) is false. -/
theorem jiang_polyanskii_conjecture_C_false : ¬ConjectureC :=
  disprove_from_good_lifts (exists_good_lift lift_expansion_failure_bound)

#print axioms jiang_polyanskii_conjecture_C_false
end JiangPolyanskii
