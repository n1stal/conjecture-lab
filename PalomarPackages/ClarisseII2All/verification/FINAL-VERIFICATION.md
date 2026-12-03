# Final source-closure verification (3 December 2026)

**Result:** a single full refutation of Clarisse's proposed optimal family
for random Schmidt robustness, Conjecture II.2 in the 2005 arXiv preprint
quant-ph/0512012v1 and Conjecture 2.4.2 in the 2006 doctoral thesis
quant-ph/0612072. The strict physical robustness inequality holds for
explicit normalized pure states in every integer Schmidt rank k≥2,
and for the stated continua. This is not a proof or disproof of the
separate universal Schmidt-ball Conjecture II.1 for k≥3.

## Exact proof closure

- Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.
- Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, pinned package closure
  in lake-manifest.json.
- Complete 126 proof/interface modules in BUILD_ORDER.txt plus Solution,
  with 128 total .lean files including independent Challenge.
- Every Lean file begins with a module header. No proof placeholders or
  extra axioms outside Challenge. All strict proof compilations used
  one Lean worker and warnings treated as errors.
- Fresh independent project output, canonical pinned dependency-only
  external libraries. No reused compiled project objects.
  The first 125 modules and initial five-endpoint Solution passed
  in [fresh full replay](fresh-full-source-replay-20261203.log).
  The rank-two module and final seven-endpoint Solution were then checked
  against those same fresh outputs, with no changes to the prior 125 sources:
  [fresh extension replay](fresh-rank-two-extension-replay-20261203.log).
  All seven final theorem declarations depend on exactly
  propext, Classical.choice and Quot.sound.

Selected endpoints (one comparator configuration, seven declarations):

1. `ClarisseII2.clarisse_conjecture_II2_false`
2. `ClarisseII2.clarisse_II2_witness_counterexample`
3. `ClarisseII2.exact_conjectured_bound`
4. `ClarisseII2All.two_amplitude_counterexample`
5. `ClarisseII2All.clarisse_II2_normalized_counterexample_all_k`
6. `ClarisseII2All.two_pair_rank_two_counterexample`
7. `ClarisseII2All.clarisse_II2_rank_two_counterexample`

The exact shared Statement definition block is byte-identical to the
prefix of the independent Challenge. The Challenge imports only the
canonical pinned dependency environment, and compiles independently,
with exactly seven intentional theorem placeholders:
[Challenge receipt](challenge-final-20261203.log).

Both canonical exports were produced using the pinned toolchain's
leanexport and all seven theorem targets with standard primitive names;
[export digests](export-digests-20261203.txt).
The usual `lake comparator` structural/axiom stage advanced to
both independent kernel-replay invocations, without any structural,
definition or axiom mismatch. Local replay through the externally
sandboxed kernels could not start: bubblewrap could not create
its loopback NETLINK_ROUTE socket (Operation not permitted).
The intact [local comparator receipt](structural-comparator-local-20261203.log)
records exit 1. No sandbox was disabled or bypassed. This is **not**
a completed multi-kernel hosted-verifier acceptance; external official
mechanical verification remains to be performed.

## Mathematical review and provenance

Each exact mathematical candidate was independently audited by a
separate AI mathematical research agent, including its connection to
the genuine complex Schmidt-number cone. The three source documents
and the corresponding independent reviews are attached alongside
this receipt. The source proofs refute the equality of true robustness
and its optimized witness bound, not merely an inconsistency in the
printed factor d². The same factor is repeated in thesis Eq. (2.12).
A consistent change of identity-noise normalization preserves the strict
counterexamples. The exact k=3 instance also excludes the literal
factor-sixteen reading by proving L3 < R3 < 16 L3.

No author has been contacted or endorsed the work. No human peer review,
exhaustive priority or Palomar registration is claimed. Prior
Gurvits–Barnum formalization attribution and licence are retained in
THIRD_PARTY.md, NOTICE, thirdPartyLicense.txt and the included D5
source headers.

The seven-page paper at paper/paper.pdf was generated from the supplied
LaTeX source without unresolved TeX references or overfull-box warnings;
all seven rendered pages were visually inspected. The package contains
sources, mathematics, attribution and verification receipts only,
not project build artifacts or raw exports.

SHA256SUMS is the complete file-integrity manifest.
MANIFEST.tsv records every Lean source's exact digest and provenance.
