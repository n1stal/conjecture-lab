# Exact fixture verification

Run `python3 check_fixture.py` from this directory. No third-party dependencies are required. It checks all 65,536 local deterministic pairs by integer arithmetic, the rank over the prime field of order 1009 (which certifies rational rank), biclique components, coverage of events, and the negative tangent quadratic form for the explicit matrix in the [notebook](../bell-facet-violation.md).

This is a counterexample to a purely classical proposed intermediate criterion, **not** to Gill's conjecture. The facet has an actual quantum violation. The partial Lean proofs mentioned in the notebook have been locally checked; their standalone public replay package is not yet included here.
