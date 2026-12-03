# Palomar port verification (2026-12-03)

The original immutable certified result is preserved at https://github.com/n1stal/conjecture-lab/tree/bdc25fbf863c45999e93bc8f60742e3e48ea51e5. The proof port changes module visibility/layout and places the actual standard statement definitions in `EBMagic/Statement.lean`; they are duplicated verbatim in `Challenge.lean`, without any local imports in that independent Challenge. It does not weaken any claim or change the exact seed.

- All 23 proof/interface modules passed a fresh strict warnings-as-errors Lean 4.36.0 replay. `EBMagic.palomar_main_result`, `EBMagic.eb_pauli_counterexample`, and `EBMagic.explicit_eb_pauli_counterexample` depend only on `propext`, `Classical.choice`, `Quot.sound`. See `port-v2-replay.log`.
- Challenge independently elaborated and exported using dependency-only canonical Mathlib paths. Its single intended statement `sorry` is the only warning (`challenge-only.log`); no Solution or proof-project outputs are on this path.
- The pinned toolchain's `lake comparator` was run on separately produced full exports with the exact required primitive/builtin targets. It passed its structural constant/type comparison and permitted-axiom check, reaching the kernel-launch phase. The local sandbox then failed to create its loopback network-namespace route (`bwrap: ... NETLINK_ROUTE ... Operation not permitted`) before starting either verifier. Thus the local run is **not a complete Comparator acceptance**; this environment restriction does not establish a proof failure. The exact source is ready for the authoritative hosted mechanical verifier, which will run its sandboxed kernels. See `comparator-final-local.log`.
- Metadata parsed and validated against upstream public formalization.yaml JSON Schema; all source relationship values use the v0.4 contract. Source-header and line-cap check passes all local `.lean` files; Challenge is 132 lines (under 100 KiB).
- `replay-port.sh` reproduces the clean source checks; `CHECK_COMPARATOR=1` also attempts the same independent exports and standard sandboxed Comparator. No sandbox-disabling option is used.
- The intended containing repository root licence is Apache-2.0. This nested project contains no duplicate licence file and no prebuilt Lean artifacts.

## Pins and exact hashes

Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`); Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```text
d1955fd08490e99c82e09ad85cda671ec577e2f8439965857ef258ea9855bbc0  Challenge.lean
dc64ec52aacda05b979dc548728678f1ff41751ef885fc50c045291244c2f8c0  EBMagic/Statement.lean
cc462a636df0334a9ce107e5f63dc2ea27c2b75e955bc822c6157bb3a42273af  Solution.lean
d2df79c3e56ee196781a48aa202441b625d5440ba8095677fa9aac6699411f7d  comparator.json
1860e3a1a74e16c4c9007f2d5f15b4dea5115730c121f1c8a35fc6b67857e75d  formalization.yaml
7dd88c6e31bf0089926a158af0b40e0218ee9f94d82a7489e0df458b1c256d0a  lakefile.toml
dbad4efa95196aa5b7725b5d92dd7c330c472b527566c878d0477765459e9601  lake-manifest.json
582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a  lean-toolchain
995e55e68ae900fdaed049e6255c20a2c474f85bef84419d3c2dec88451c1967  port-v2-replay.log
428948d3bec2e9cd84b33a081bcb4c9827587f6cf715cdd0380d7b43844e6bb8  challenge-only.log
bff4bbf71a0b76d9282dc0a1855ec7b7cecca64f0405b2b83892d633496a7c31  comparator-final-local.log
ee0855462bcd6a2b9ff5c95afcabc95ff053ccb87743e75fa03c5c47a3d4c4a7  .lake/challenge-full-export.ndjson
639927585a733f0b2c8f598d2b68ef6ef91383621f53cd9f569641334a9e69d6  .lake/solution-full-export.ndjson

```
