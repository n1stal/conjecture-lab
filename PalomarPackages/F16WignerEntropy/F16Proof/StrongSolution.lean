module
public import F16Proof.RenyiLow
@[expose] public section
namespace F16
/-- Literal all-density Shannon and all-subquadratic Rényi targets,
with explicit, mode-independent positive margins. -/
theorem uniform_entropy_gaps : ShannonTarget ∧ RenyiTarget :=
  ⟨uniform_shannon_gap_960, uniform_renyi_gap⟩
#print axioms uniform_entropy_gaps
end F16
