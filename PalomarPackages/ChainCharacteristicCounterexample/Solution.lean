module
public import GeoAggregateFinal
@[expose] public section
namespace ChainChar
theorem lazzaro_wakefield_weiss_conj47_false : ∃ M:Matroid E, M.E=Set.univ ∧ M.eRank.toNat=4 ∧
    chainCoeff M 2 ^ 2 < chainCoeff M 1 * chainCoeff M 3 :=
  lazzaro_wakefield_weiss_counterexample
#print axioms lazzaro_wakefield_weiss_conj47_false
end ChainChar
