# A 38.5% frequency bound for finite union-closed families

**Verified statement.** In every finite union-closed family of distinct finite sets with a nonempty member, some element occurs in a fraction strictly greater than 385000001/1000000000 of the sets. Thus the infimum of maximum frequencies is at least this constant (not asserted strictly greater). This does **not** prove the half-frequency conjecture.

* Start with `lean/RecoveredFinal385.lean`, theorem `FranklRecovery.Final.union_closed_frequency_gt_385`.
* The original staged Lean kernel build completed on 3 December 2026; the final theorem uses only `propext`, `Classical.choice`, and `Quot.sound`. See [acceptance](audit/FINAL-ACCEPTANCE.md), [actual final print](receipts/FINAL-AXIOMS.txt), [input credits](PROVENANCE.md), and [proof-module manifest](SOURCE-MANIFEST.json). This canonical bundle contains source and data only, not prebuilt local proof objects.
* A fresh full kernel rebuild from this exported artifact was not performed as part of packaging. The original verified build was staged, and its object hashes are provided for audit, not a prerequisite to reproduction.

## Independent cold replay

Use Python 3 (do not use -O), Lean **4.36.0**, and Mathlib **fc4f59e577feb1a4956671bc04ac18aaaf8cd842**. Install Elan/Lake; initialize pinned Mathlib and its standard cache. From the archive root:

```sh
sha256sum -c SHA256SUMS
python3 replay.py --verify-sources
python3 numerical/crosscheck_lean_planes.py
lake update
lake exe cache get
lake env python3 replay.py --jobs 1 --out build-cold
```

The cache command is for external Mathlib dependencies only. The output path for the first proof replay must be empty. The driver validates every local source hash and import; then compiles in dependency order with warnings treated as errors and checks the final axiom list. The local object output takes precedence over external dependencies. Do not supply another copy of this project's objects through LEAN_PATH. If the external cache is unavailable for the pinned revision, build the exact Mathlib dependency normally; do not change the pin. The full arithmetic and coverage replay can take many hours and some individual modules are memory intensive. Keep sufficient free RAM and disk; a serial build is recommended. `--resume` is only for continuing your own previous trusted replay with receipt-verified local objects, never for claiming a fresh cold verification.

## Optional independent numerical check

The Lean proof does not run or trust NumPy, an optimizer, or the following auxiliary scripts. For an accessible independent check of the continuum witness, install Python 3 and NumPy, then run:

```sh
python3 numerical/rational_replay.py numerical/rational-witness.json numerical/features.npz
# To generate the 38,400 outward-enclosed feature boxes again:
python3 numerical/rational_native.py --sub 192 --out features-fresh.npz
python3 numerical/rational_replay.py numerical/rational-witness.json features-fresh.npz
```

Array values, not ZIP metadata across NumPy versions, are the relevant comparison. Mathematical proof parameters and the local bounds are exact rationals. The source certificate verifies all real native posterior values through semantic covers, not a finite list of families. The 39/59 numerical tables are credited to Peng. See PROVENANCE.md and audit/ for scope and status.
