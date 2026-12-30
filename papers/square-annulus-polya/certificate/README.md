# Reproduce the certificates

These are interval and variational certificates, not sampled numerical eigenvalues. Run the core verifier with Node.js supporting ES2020 BigInt (no dependencies):

    node run.js > strict.out
    diff -u strict-results.json strict.out

The core test evaluates both original verifiers in separate JavaScript contexts and asserts their main counts and negative controls. The Dirichlet frozen source SHA-256 is 644ee6ccd17987c2449bd4dfc760231b38eb11242843568b6874135473ef782d.

### Independent recomputations

From this directory, in an ordinary writable working directory:

    node neumann_independent.js > neumann.out && diff -u neumann-independent.json neumann.out
    python3 -B independent_uniform.py > uniform.out && diff -u uniform.txt uniform.out
    python3 -B independent_regions.py > regions.out && diff -u regions.txt regions.out
    c++ -O2 -std=c++17 independent_sieve.cpp -o sieve-indep
    ./sieve-indep > endpoints.out && diff -u integer-endpoints.txt endpoints.out
    python3 -B fem_charpoly.py > charpoly.out && diff -u charpoly.txt charpoly.out

Only the last optional independent check requires SymPy. It assembles mass and stiffness by independent cyclic templates and computes exact characteristic polynomials; all their roots are real, and the positive/negative Descartes sign-count bounds sum to 105 with nonzero constant coefficient, certifying the reported inertias. No numerical eigensolver is used. The C++ sieve uses the divisor identity for sums of two squares rather than pair enumeration. The Python uniform panel checks 34,585 cells without adaptive pruning. The second Neumann implementation uses unordered square pairs, strict integer rectangle-row binary searches, reversed vertex order and fraction-free inertia; it is the strict-only edition. Its displayed decimal minima are diagnostics, not acceptance thresholds.

### Controls

* Removing the Dirichlet odd–odd mass bound leaves exactly three unresolved fine cells. They are **not** counterexamples.
* Twice the true Dirichlet corner charge is rejected near squared wall radius 1/2.
* Changing the Neumann reference level from 44 to 43 changes the positive inertia from 6 to 5; these are finite-element subspace counts, not the exact continuum eigenvalue count.
* Dirichlet tests include modes on the threshold; Neumann tests exclude them. Reversing this distinction is not an allowed optimization.

Ordinary floating square roots in the core verifier only seed an integer floor, corrected by exact inequalities. The spectral ellipse comparisons and reference-matrix eliminations use arbitrary precision where necessary. Test inputs, source and stdout are all in this directory; no network or private model/data files are needed.
