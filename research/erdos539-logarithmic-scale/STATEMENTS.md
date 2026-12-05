# Exact checked scope

The actual natural-number division cofactors are `a / a.gcd b` for all pairs in a finite subset A of natural numbers, including zero as in the formal problem statement. The new theorem proves the original zero-inclusive threshold is at least sqrt(n) exp(sqrt(log n)/64000) for every sufficiently large n. The corresponding positive-integer version follows. Combining this new lower bound with the **prior** positive-integer upper construction of Schmitt et al. gives the logarithmic scale of the correction: H(n)=sqrt(n) exp(Θ(sqrt(log n))). The upper construction is recalled and credited, not an additional new Lean endpoint.

[Actual final Lean theorem](lean/SharpSolution.lean) and [independent mathematical/semantic audit](verification/INDEPENDENT-AUDIT.md). See also the [exact fresh replay receipt](verification/REPLAY-RECEIPT.txt).

Neither the optimal coefficient multiplying sqrt(log n) nor the actual multiplicative Θ-order is resolved. A later sharper lower-coefficient mathematical investigation is not included as a verified result in this package. The earlier qualitative unboundedness of H(n)/sqrt(n), the power exponent, and the upper construction are all prior work.
