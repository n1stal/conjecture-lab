# Actual theorem crosswalk

Original [Erdős–Graham, 1979, printed p.336](https://users.renyi.hu/~p_erdos/1979-07.pdf#page=12), repeated in the [1980 monograph, p.20](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=16): the two explicitly separate infinite-set questions ask for the largest existing natural density and whether upper natural density can be larger.

The literal model [EG1979Base.lean](source/EG1979Base.lean) defines actual sets of natural numbers, avoidance for every positive n of {n,2n,3n}, actual positive prefix cardinality and reciprocal mass, and real density and logarithmic density. The witnesses are actual infinite sets (even 3-adic valuation and explicit scale-64 separated blocks), not a sampled approximation. [EG1979Final.lean](source/EG1979Final.lean) exposes:

- `ErdosGraham1979.erdos_graham1979_infinite_density_questions`: the IsGreatest statement for exactly 3/4 among natural densities of all infinite triple-free sets, and an infinite triple-free set with upper natural density >3/4.
- `ErdosGraham1979.max_natural_density`: exact maximum natural density 3/4.
- `ErdosGraham1979.max_lower_density`: exact maximum lower natural density 3/4, without assuming density exists.
- `ErdosGraham1979.max_upper_log_density`: exact maximum upper logarithmic density 3/4.
- `ErdosGraham1979.upper_density_can_be_larger`: explicit strict separation, via upperWitness with limsup at least 7/9 in the supporting source.
- `ErdosGraham1979.mass_dual_bound`: actual finite reciprocal-weight dual inequality for arbitrary triple-free A and every positive prefix.

The manuscript also proves natural/logarithmic rigidity as mathematical-only additional results. The maximum upper natural density equals the known finite extremal limit by a direct separated-block construction; this observation is credited, not a new formal endpoint or a solution to the numbered finite-limit/irrationality problem #168.
