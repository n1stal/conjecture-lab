# Linear stability for union-closed size and dense Frankl-complete configurations

Private mathematical proof package. This is **not** a proof of unrestricted Frankl's conjecture.

The actual 33-module all-cardinality minimum-weight stability proof was isolated-fresh checked against Lean 4.36.0 and pinned Mathlib. The twelve dense-FC companion modules were separately staged and freshly checked against those verified fresh parent objects. All corresponding checked object hashes agree byte-for-byte, and all twelve staged/fresh companion logs agree. The included source-only replay can rebuild the 45 modules from the pinned external libraries alone; a redundant 45-module monolithic rebuild has not been run.

## Exact scope

* All cardinalities and finite grounds: the symmetric difference from a genuine canonical minimum-weight union-closed family is bounded by an absolute constant times the integer weight excess. This reconstructs hereditary downset edge stability in an elementary way, credits Ellis–Keller–Lifshitz and Balla–Bollobás–Eccles, and proves the union-closed stability direction discussed by Eccles. The sharp linear-rate example in the paper is mathematical, not a separate formal theorem.
* For a genuine finite union-closed family F and any marked nonempty set J, if F contains at least two-thirds of the pure subcube on J, some element of J lies in at least half of F. Stronger uniform mean: the average size of A intersection J is at least |J|/2. No assumption on exterior coordinates. The uniform mean threshold is sharp: an actual all-dimensions construction for |J|≥3 lies just below two-thirds, fails this mean inequality, and uses all marked coordinates. It does **not** refute the existence of an abundant coordinate.
* The existential marked-core threshold is strictly below two-thirds: a fixed explicit positive constant epsilon = 1/[288(rootRate+1)(fcLambda+1)] with scale=2^32769, rootRate=129+8scale and fcLambda=18+12scale works for every finite union-closed extension of every (not necessarily union-closed) configuration supported on J of density at least 2/3−epsilon. This existential result does not extend the sharp uniform mean below two-thirds.
* In particular, near-minimum weight gives a genuine half-frequency under the previously proved three-quarters pure-subcube corollary, with an explicit absolute near-minimum scale.

These marked extension statements are distinct from ambient-density theorems about the whole family. Karpas already proved a stronger ambient-density criterion below one-half. The relative rising argument credits Rodaro and Reimer, and the comparison with prior work is explained in the paper. Bounded priority review is not comprehensive clearance.

The principal literal declaration names and their modules are in MANIFEST.json. Every listed endpoint prints precisely the standard Lean axioms propext, Classical.choice, Quot.sound. No numerical optimization or assumed external stability theorem enters the checked proof.

## Reproducibility

Python 3 on Linux, Lean 4.36.0, and built Lake packages for Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Run:

    python replay.py --lean <path-to-lean> --packages <lake-packages-dir> --out <new-empty-path>

The script requires 5.5 GiB available at module starts, stops after sustained availability below 4 GiB, and caps a module's RSS at 2.5 GiB. It uses no previously compiled project objects. SHA256SUMS gives exact checksums; MANIFEST.json records dependency order and endpoint names. The parent fresh logs and receipts, all 12 companion staged/fresh logs and receipts, and independent audits are bundled.

The 11-page PDF was rebuilt through three LaTeX passes, visually reviewed on all pages, and reports no reference or overfull warnings on the final pass. The earlier verified 38-module v3 package is preserved separately and its SHA is recorded. Mathematical exploration, drafting, and formal verification used extensive Codex AI assistance. No publication or external filing is implied.
