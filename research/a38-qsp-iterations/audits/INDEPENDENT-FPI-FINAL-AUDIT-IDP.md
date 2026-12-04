# Independent raw semantic audit of the degree-six FPI obstruction

**Verdict:** PASS, independently of the compiler owner. This is a semantic
and mathematical source audit, not a new kernel run.

## Immutable inspected endpoints

- `FPIRawStatement.lean`: SHA-256
  `8fe735f4e6f0671518cef686b82cc1d2058b8d347a5fbeea2b37d27696dddab2`.
- `FPISolution.lean`: SHA-256
  `66c04b29bfa3b8f03cf66bf268abab99cdfa0ee0b55c64c7d821eb5eabf9dcf8`.
- `FPIPhysicalUniqueness.lean`: `db09a718557d4fe049acd1a7816cd0eedfe58cb72d8ffc779390abec65e5c354`.
- `FPIPhysicalCompact.lean`: `8493010e1f1da3190d3a7ae4e4d4a57507603acd96955eb7218368426d640f46`.
- `FPIActual.lean`: `9db14a230cb0fec5133de9eba19156787a77c9c6133b74e87b6aa33096915025`.
- `FPIBasins.lean`: `3a424972f8162214fb36d1b95647fa8e2953cacca5fc4e14bc50314bc6367b7b`.
- `FPIOuterModel.lean`: `7f34b48a176fe4e4767d0513604095c6ec2f75fd48b8a86472bf7e8521ae2099`.
- `FPIStability.lean`: `15e7aa852a8a8bd5a05f045f0f58b056edd8d518eea6cef57b3956c931e58e03`.
- `FPIErrorOrbit.lean`: `6a5fbcd2781671095f9ef82f699ec631cc2cc766276dd76d5a4d9d0fd6d60f5a`.
- `FPISchur.lean`: `9efc15c8913ac2d601e65152ad23fe3b69f361e9e3b847b15e9647d09f0a776f`.

Canonical endpoint logs report exactly `propext`, `Classical.choice`,
`Quot.sound` for the raw result, winding certificate, physical phase
uniqueness, and the full failure theorem. Fresh replay is assessed by its
own receipt.

## Literal source comparison and proof scope

1. Dong, Lin, Ni and Wang,
   [arXiv:2307.12468v1](https://arxiv.org/pdf/2307.12468v1), §2.1, equations
   (2.1), (2.5), (2.7)–(2.9), and §2.2, equation (2.11), define the
   symmetric QSP matrix, reduced phases (central phase doubled), actual
   Chebyshev response coefficient map, and zero-start iteration with
   step size 1/2. The raw endpoint duplicates these definitions using the
   literal two-by-two complex rotation matrices, three physical half-blocks
   and transpose, and proves uniqueness of the response map, not just a
   selected finite sample. The target has genuinely degree six, even
   parity, and a uniform gap from magnitude one on the entire interval.
2. Wang, Dong and Lin,
   [arXiv:2110.04993v2](https://arxiv.org/pdf/2110.04993v2), §4.2 and
   Lemmas 18–19, select the positive-leading inside-root complementary
   factor for the maximal branch. With imaginary-response encoding
   (obtained from real-response encoding with the appropriate end-phase
   rotation and target sign), the complement is Re U00 + i Im U01.
   At zero phases it is w^6. The source circle variable w=e^{iθ}
   reduces to z=w² by even parity. Thus multiplying that complement by
   z³ gives a real-coefficient degree-six polynomial. Positive leading
   coefficient and no zero with |z|≥1 are the genuine maximal (inside-root)
   branch, not an unrelated polynomial criterion. The actual Schur
   recursion proves this for all complex points of the closed disk
   before reciprocal reversal, including the full alpha interval.
3. The three-coordinate invariant subspace is proved from the physical
   response polynomial; actual doubled reduced iterates project to the
   exact (E,u,w) recurrence. Each reference is locally attracting:
   lower-triangular derivative has three diagonal entries in [0,1),
   and explicit positive diagonal scaling makes a strict contraction.
   The basin sets are open in the target parameter. If every target on
   the connected interval admitted an arbitrarily close visit to a
   maximal lattice lift, these open disjoint basins would cover the
   interval and the winding label would remain zero, contradicting the
   barrier. Negating arbitrarily close visits yields a positive uniform
   separation over *all* times and all lifts for at least one strictly
   admissible degree-six target.
4. The barrier uses the actual 554-step integer replay, with kernel
   decisions for each finite row, exact safe angle bounds, proved
   trigonometric rounding estimates, and global orbit error budget.
   The certified doubled exterior phase exceeds 6.4 less an error
   <0.01, hence exceeds 2π. The scalar inequality
   |g3(E,u,w)|≤|sin u|≤u−2π for u≥2π makes this barrier permanent.
5. Equality of all physical matrices implies equality of all polynomial
   coordinates; nonzero reference leading coefficients recover sine
   and cosine of each doubled phase, one at a time. Therefore exactly
   the genuine phase-period lifts can produce that physical response.
   The compact torus wrap plus continuity excludes even an arbitrary
   index-sequence limit of the full matrices to this maximal response.
   This is stronger than nonconvergence of unwrapped phase coordinates.

The [actual OQP A38](https://openquantumproblems.com/p/A38) explicitly asks
whether the iterative methods converge to the maximal solution, or an
admissible failure example. This endpoint refutes universal convergence
of the prescribed FPI to that maximal branch. It does **not** assert
that the coefficient residual cannot converge to zero on a different,
non-maximal branch, and it does not contradict the known small-l1
contraction guarantee. The prior strict undamped Newton counterexample
is a separate half of the same A38 question. No separate claim about
damped Newton, adaptive solvers, or the non-iterative inverse algorithms
is made.
