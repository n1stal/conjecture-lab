# Reproduction and checks (combined v2)
Pinned lean-toolchain and lake-manifest.json specify Lean 4.36.0 and Mathlib
commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Run ./verify.sh to build Solution and strictly replay all 42 reachable local
mathematical modules. REPLAY.log records a single fresh replay of the exact
release sources, deleting preexisting compiled local objects beforehand.
Every local Solution module passed with warningAsError=true.
REPLAY.log SHA256: 8c3bdb5465aca4fbb8b37e8d69d6f967c16b372e8bea9f00fdbabfc6c202ec53.

Challenge.lean is standalone (only Mathlib imports), with the two expected
open theorem placeholders. Exact raw elaborated types and bodies were
compared for all source-facing local definitions, QRank constructor and
projections, and both theorem types, excluding only the selected proof
bodies. Both raw dumps were byte-identical, 2,818,460 bytes, SHA256
ee8a9dfd3388fe4ca96d75cdcecd5f1ffcf5cea3f37eda3261af9db469f950e7.
The distinguished left ambient subspace is written by the kernel of
second projection, exactly equal to the range of the first inclusion.
The q-system is the literal block-matrix image, definitionally equal to
the semilinear map's underlying function. This avoids unrelated generated
proof-name dependencies in the compared model.

Selected proof axioms (both declarations): propext, Classical.choice,
Quot.sound, no sorryAx or native computation axiom.

Independent clean replays of the earlier exact source cores, before the
final equivalent model hygiene adjustments:
- 34/34 free-product modules: manifest SHA256
  fd867e30d1179e6c8bbed8e3e5a42ee0e2fc1ea4502b0244475190a958a95dc9,
  REPLAY.log SHA256 c4da0e2f56672100245e096842f8826c0b2c8f683c5cd33108cf4b549a47d114,
  origins SHA256 bf8a1b7e1cc9dcfda28381b9a22bcffb3048cc4e3fb592968011121dd630f48a.
- 33/33 evasive-criterion modules: manifest SHA256
  7e475b3b3aacb0305d45b12307a5fcc26d7c6b37aa79c71b6f44b7d73ca5fc5f,
  REPLAY.log SHA256 3cedab139f1bde08d876360fb01d69640dc9fe927e71a30732937d8f847d5e44,
  origins SHA256 b83da32f1e4cf585084e4b19cb5d09b0a76767de96f6ca6329c9aee7a18e0db8.

The initial v1 archive remains unchanged SHA256
0a423f3a901e1e100241dc1d6bf355a3507dda907512d9dbe5b91dd52deeff90.
Combined v2 adds the independently identified §6(3) fixed-field result
and retains the first full representability-closure theorem.

Local mechanical verification is not a hosted registry acceptance, editorial
judgment or human peer review.
