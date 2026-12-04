# Exact parity-unanimous Bell hierarchy

**Jaime Nistal / Conjecture Lab — 4 December 2026**

Seven-page mathematical manuscript: [paper.pdf](paper.pdf), with
editable LaTeX [paper.tex](paper.tex).

For the actual parity-unanimous Bell functional in Eq. (11) of
[Faleiro et al., arXiv:2603.17030v2](https://arxiv.org/html/2603.17030v2),
we prove its exact full-subset nonsignaling value for every N >= 2
and output count k >= 2. It is 2 for even N, 0 for odd N with k=2,
and 2^N/(2^(N-1)+choose(N-1,(N-1)/2)) for odd N and k >= 3.
For odd N >= 3,k >= 3, all finite-dimensional quantum behaviors
have a uniform positive deficit from the NS value, while a normalized
physical N-qutrit reflection experiment strictly violates the
local bound 1. This establishes the source's numerical even-party
observation and gives a strict all-odd hierarchy. The source's
separate qutrit optimal-dimension conjecture remains open.

## Literal source endpoints

* `UnanimousNS.unanimous_ns_complete`: exact all-N NS maximum
  and odd binary identity.
* `UnanimousNS.unanimous_odd_complete`: local bound and attainment,
  actual qutrit strategy, exact full NS maximum, universal strict
  quantum bound for the actual complex commuting-PVM model.
* `UnanimousNS.local_mixture_odd_upper`: explicit finite normalized
  nonnegative local shared-randomness model.
* `UnanimousNS.complex_quantum_gap`: actual Hilbert-space model,
  not a relaxation; standard three axioms.

The paper has the sharper mathematical constant K=(M-1)sqrt(2NM).
The checked quantum bound uses the conservative K0=2M^3 and
is strictly smaller than NS uniformly over all Hilbert dimensions
and output counts. The finite-dimensional Naimark/purification
reduction and sharper constant are written mathematical proofs,
not separate Lean endpoint claims. No exact quantum supremum or
qutrit optimality claim is made.

## Reproduce

Pinned Lean liblean version: Lean 4.36.0.
Mathlib revision: fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

In a new checkout with the declared toolchain and dependencies:
```sh
lake exe cache get
(cd lean && sha256sum -c ../SOURCE-SHA256.txt)
./replay-portable.sh
python3 verify_counts.py
```

The 17-module fresh source-only strict replay log records every source
hash, zero exit status, and standard axioms. It is the formal proof;
the Python verifier is additional finite arithmetic reproducibility,
not a substitute. `guard-check.sh` is the original shared-workspace
resource-guarded replay script; use portable replay elsewhere.
NS-NOTE.md and QUANTUM-NOTE.md are preserved historical development
notes (their pre-verification notices and earlier lower-witness parameter
were superseded by the final manuscript and strict source).
Independent mathematical and literal-model audit: INDEPENDENT-RAW-AUDIT.md.

Substantial OpenAI Codex assistance in the discovery, proof development,
formal checking and manuscript preparation is disclosed in the paper.
No external publication or registration is implied by this package.
