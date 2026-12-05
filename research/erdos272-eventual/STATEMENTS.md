# Exact checked scope

Research progress on Erdős Problem 272 and Szabó's kernel question, not a solution for all finite n.

- Actual native arithmetic-intersection family predicate: eventual maximum n.choose 2 + 1 + (n-1)/4, and every family meeting that threshold has a common ground point. The lower construction holds for every positive n. See source/EventualKernel.lean and source/LowerConstruction.lean.
- Exact eventual nonstarred maximum n.choose 2 + 1, with matching actual lower construction. In every finite dimension, the same upper bound holds if some ground point is missed by one or two rows. See source/SecondMaxSharpness.lean, source/SecondMaxDenseFinal.lean and source/SecondMaxFewAvoiders.lean.
- The previously established O(n) variant is recovered as a consequence, not claimed first here. See source/SzaboStrongConsequence.lean.

All eight exact terminal statements are listed in ENDPOINTS.txt, with their standard axiom lists in FINAL-AXIOMS.txt. The unrestricted exact formula for all finite n is open. The current paper does not claim the previously explored general fixed-lattice or equality-classification extensions.
