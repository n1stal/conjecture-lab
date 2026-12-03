module

public import EBMagic.StabilizerWitness

@[expose] public section

namespace EBMagic
set_option maxRecDepth 1000
set_option maxHeartbeats 100000
attribute [local irreducible] wEval STAB7
lemma negative_excludes_stab (A:Op)(hneg:wEval A<0):A∉STAB7:=
  fun h => (not_le_of_gt hneg) (stabilizer_hull_witness A h)
#print axioms negative_excludes_stab
end EBMagic
