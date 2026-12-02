# Candidate certificate generation (not trusted verification)

These research scripts show how finite integer/rational certificate data were generated and optimized. Some scripts use NumPy/SciPy to propose positive vectors or exact integer matrix factors, and some depend on the original research directory layout. They are not required to run the formal proof; the exact generated certificate data are included in the Lean source closure.

A floating-point eigenvector is only a candidate. The proof checks positivity and exact integer inequalities or exact integral Gram identities in Lean. The recursive word checker, packed-mask evaluation, finite signature dispatch, source model, and all quantified inductions have formal correctness proofs. No Python assertion, eigenvalue estimate, external oracle, native_decide, or numerical tolerance is used as a logical premise of the final theorem.

For verification, use the package's pinned Lean build and verification entry point rather than these generation scripts.

The copied generation scripts use their current directory (with any required generated input tables) rather than a machine-specific output location. Run them only in a disposable research directory, not over the verified Lean package. The proof does not import any generated outputs beyond the frozen source files.
