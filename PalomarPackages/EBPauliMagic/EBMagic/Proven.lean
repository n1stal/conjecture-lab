module

public import EBMagic.PhysicalDensity
public import EBMagic.Separation

@[expose] public section

namespace EBMagic
set_option maxRecDepth 10000
set_option maxHeartbeats 150000
attribute [local irreducible] wEval STAB7 channel seed pure input IsMeasurePrepare IsPauli IsChoiSeparable IsDensity
lemma output_not_stab : channel seed (pure input) ∉ STAB7 :=
  negative_excludes_stab (channel seed (pure input)) output_magic_witness
lemma physical_channel_EB : IsMeasurePrepare (channel seed) :=
  rank_one_EB_physical (N:=channel seed) (channel_EB seed seed_norm)
lemma physical_input_density : IsDensity (pure input) := pure_density input input_norm
lemma physical_output_density : IsDensity (channel seed (pure input)) :=
  pauli_maps_density (N:=channel seed) (channel_IsPauli seed seed_norm) (ρ:=pure input) physical_input_density
/-- Exact actual-state counterexample including finite POVM, separable normalized Choi, Pauli and density certificates. -/
theorem explicit_eb_pauli_counterexample :
    IsMeasurePrepare (channel seed) ∧ IsPauli (channel seed) ∧
    IsChoiSeparable (channel seed) ∧ IsDensity (pure input) ∧
    IsDensity (channel seed (pure input)) ∧ channel seed (pure input) ∉ STAB7:=by
  constructor
  · exact physical_channel_EB
  constructor
  · exact channel_IsPauli seed seed_norm
  constructor
  · exact channel_choi_separable seed seed_norm
  constructor
  · exact physical_input_density
  constructor
  · exact physical_output_density
  · exact output_not_stab
/-- Kitzinger–Eisert–Kunjwal Conjecture 4 is false. -/
theorem eb_pauli_counterexample :
    ∃ N:Op→Op,IsMeasurePrepare N ∧ IsPauli N ∧ IsChoiSeparable N ∧
      ∃ ρ:Op,IsDensity ρ ∧ IsDensity (N ρ) ∧ N ρ ∉ STAB7:=by
  refine ⟨channel seed,physical_channel_EB,channel_IsPauli seed seed_norm,
    channel_choi_separable seed seed_norm,pure input,physical_input_density,physical_output_density,output_not_stab⟩
#print axioms output_not_stab
#print axioms explicit_eb_pauli_counterexample
#print axioms eb_pauli_counterexample
end EBMagic
