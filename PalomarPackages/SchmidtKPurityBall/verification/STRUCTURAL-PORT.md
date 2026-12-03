# Version 3 exact structural-comparator port (3 December 2026)

This is a separate source-layout correction of the immutable version-3
mathematical package. It neither changes the paper nor weakens any theorem.
The first hosted check compiled the mathematical closure but found a
structural mismatch in the proof-side definition of PPTBoundary.prodVec.
Here every local definition appearing in the transitive endpoint interface
is defined in Statement.lean and duplicated byte for byte in the independent
Challenge.lean. Specifically the seven moved definitions are dyad, prodVec,
purity, eFrob, Mat, rankK and schmidtK. Their original proof modules import
the exact common definition block. Challenge imports only pinned Mathlib,
never the implementation; Solution imports the implementation and not
Challenge. No proof substitutes or extra axioms are used.

## Fresh checks
- Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9); Mathlib
  fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
- All 158 proof/interface modules in BUILD_ORDER.txt and Solution.lean
  rebuilt from source into a fresh output directory using dependencies
  only. This strict warnings-as-errors replay passed at 16:43:26 UTC.
  Its log is structural-port-proof-replay-20261203.log (SHA256
  79e34f0c5c6af503ef0538e6b13d0324310bc1d1c20b3eea44c8d53d73ff363a).
  All five comparator endpoint theorems use exactly propext,
  Classical.choice, Quot.sound.
- Challenge independently elaborated with dependency-only load paths,
  without any proof project output, and exactly five intended theorem
  placeholders (see structural-port-challenge-20261203.log).
- Every one of the 160 submitted Lean sources begins with module.
  Challenge is under 100 KiB. Source checksums and provenance in MANIFEST.tsv.
- Standard pinned-toolchain leanexport on independent challenge and proof
  outputs produced the exact complete exports (not distributed):
  challenge c81b33bb234ead650d136f4c25b24fff9bc11d65faac9523844c6047d0ce98c3;
  solution 886d4a97a10bb437a0fdc5f9a588f5fe982ab64c64ebeb90be18302b6c90c5e9.
- The unmodified lake comparator with comparator.json accepted the structural
  constant/type comparison and permitted-axiom gate and attempted both the
  nanoda and Lean default isolated kernel launches. At launch, the environment
  rejected bwrap's loopback NETLINK_ROUTE creation (Operation not permitted),
  before either isolated verifier ran. See structural-comparator-local-20261203.log,
  SHA256 bff4bbf71a0b76d9282dc0a1855ec7b7cecca64f0405b2b83892d633496a7c31.
  This is **not a full local comparator acceptance**: hosted standard
  mechanical verification remains required. No isolation is disabled.
- Source relationships in formalization.yaml retain all original prior
  credits; Gurvits--Barnum is explicitly "adapts" because its known
  separable-ball theorem is a proof input.

The mathematical scope remains the dimension-independent strict enlargement
of the squared Frobenius radius-k Schmidt-number lower bound and the
associated absolute purity guarantee. No optimal constant or resolution of
an unrelated conjecture, registry acceptance, or human peer review is claimed.
Previous receipt files are historical evidence for earlier source layouts;
this dated structural-port receipt and dated logs govern the new package.

## Exact interface hashes
Statement.lean b2be4b5d78f639a434db28a3dbf41fc3d7e7ec21cc6e7306313d2f7186b5a58b
Challenge.lean d3faac7e3933f6271f3dfdc7d85aae9667f6386e3a421f7c2699051f96dba438

Use replay.sh with a pinned dependency-only path. CHECK_COMPARATOR=1
also performs independent exports and attempts the normal sandboxed
comparator. The package contains sources, paper, metadata and receipts,
not compiled project objects, dependency caches, or exports.

