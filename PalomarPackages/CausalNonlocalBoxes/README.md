# Exact same-order and adaptive-order nonlocal-box conversion

**This is a source-only registry draft.** The two original exact projects were
strictly checked and freshly replayed before porting; the prefixed import path,
new wrapper declarations, independent Challenge and hosted comparator have not
been rerun. No production filing or external priority claim follows.

For independent binary-input modular boxes of sizes d_j ≥ 2 in a common
predetermined fixed order, an exact mod-e target is possible with arbitrary
ordinary classical tapes and almost-sure finite local stopping iff e divides a
finite prefix product. For general finite uniform permutation target tables
and homogeneous q-boxes, exact simulation iff the whole normalized monodromy
group is solvable and its order divides a power of q; if so a deterministic
finite common stopping bound and one shared uniform base label suffice.

With finitely many distinct resources of size product D, even arbitrary
crossed or outcome-adaptive local query orders require e|D for exact modular
conversion; otherwise actual average-input total variation error is at
least 1/(4D). The decision tree is chronological with independent local
inputs; the proof does not assume an arbitrary pairing of transcripts.

The separate three-PR trial realizes output-dependent query order: after
Alice's first output, the second query label is either 1 or 2. The exact
trial law has synchronized local failure probability 1/4 and three successful
uniform modular labels. Independent fresh repeats yield exact mod 3 and
expected cost four boxes, with eventual success probability one.

The main source is Bodor, Kálmán and Koniorczyk, *Error-free interconversion of
nonlocal boxes*, Phys. Rev. A 106, 012223 (2022),
[DOI](https://doi.org/10.1103/PhysRevA.106.012223),
[arXiv:2201.09554v2](https://arxiv.org/abs/2201.09554v2). The scope is
common fixed definite order, not merely general acyclic or output-dependent
local query order, and not coherent indefinite causal order. The authors'
crossed two-box protocol is already known and not superseded in expected cost
by our three-box example. Credit Barrett et al. (2005),
[DOI](https://doi.org/10.1103/PhysRevA.71.022101), for mixed-radix carries.

## Exact source provenance

* CausalProof/ contains the union of the prior 16-module and 22-module
  fresh strict closures, 28 distinct modules. All ten common files match
  exactly. The only changes to their bytes are local module-name prefixes.
* Challenge.lean imports **only Mathlib**. It contains the raw model,
  independently declared under identical canonical names, plus exactly
  five intentional theorem holes. It imports no proof or theorem from the
  local proof project. The valid model constructors' proof fields and
  exact finite-type instances are retained.
* Solution.lean imports the proof closure and contains exactly the same
  five theorem signatures. There are no intentional holes.
* ORIGINAL-LEAN-SHA256.txt and audit-port.py check exact import-prefix
  transformation, raw statement identity, dependency closure and absence of
  placeholders. provenance/ preserves original fresh logs, source audits and
  mathematical papers/notes. The monodromy mathematical note predates its
  final exact replay; read the fresh log for final status.
* Pinned Lean: 4.36.0; Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
  Run the separate strict replay and raw comparator via provided scripts.
  The new wrapper has not been executed.

Substantial AI assistance by OpenAI Codex in proof discovery,
formalization, auditing and writing. Author: Jaime Nistal.

Independent comparison adapter note (2026-12-04): the single `gTarget`
definition in the Challenge and adapted MonodromyTape now writes its classical
propositional decidability argument explicitly. This is definitionally equal
to the original if-expression; all underlying theorem proof bodies are unchanged.
