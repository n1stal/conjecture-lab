# Reproducibility of the 0.38318 union-closed-set theorem

**Result.** For every finite nonempty union-closed family of finite sets
containing a nonempty set, there is an element in strictly more than
`19159/50000 = 0.38318` of its members. In particular the infimum of
the maximum frequencies is at least 0.38318. This is not a proof of the
full Frankl conjecture (1/2), and is not a historical-priority claim.

The manuscript is [paper.tex](../../papers/frankl-union-closed/paper.tex). The immutable source-only formal
certificate is `frankl-formal-38318-final-20261203.tar.gz`, comprising 3,280
reachable Lean modules, 36,691,332 bytes compressed. Its SHA-256 is

```
e419a77431200c9a7e0027daf385d0f39649edaede5ef48577211299f4fdfa04
```

The archive includes a per-file SHA-256 manifest, the exact source closure,
a strict topological replay script, the toolchain version, a proof sketch
and numerical-compression notes. The mathematical and recovery-compression
notes were recorded during development; their dated provisional statuses
are superseded by the final theorem, final axiom log, archive README, and
the accompanying manuscript. The final rational tangent point is
`q = 69090773872541 / 10^14` rather than a transcendental optimizer.

## Check the archive

Download the named archive from the repository/release preserving it. In
a shell, with Python 3 and a supported Lean installation available:

```sh
sha256sum frankl-formal-38318-final-20261203.tar.gz
tar -xzf frankl-formal-38318-final-20261203.tar.gz
cd FranklFormal38318Final
sha256sum -c SHA256SUMS
```

On systems using BSD tools, including macOS, `shasum -a 256` can replace
`sha256sum` in both commands. The digest printed by the first command must
equal the above digest; all 3,286 manifest entries must pass.

## Set up the exact mathematical library

The tested toolchain is **Lean 4.36.0**, and Mathlib is pinned to commit
[fc4f59e577feb1a4956671bc04ac18aaaf8cd842](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).

If a built copy of the exact Mathlib checkout and its dependencies is not
already available, prepare it separately using [Mathlib's installation
instructions](https://leanprover-community.github.io/install/). For
example, with elan/git installed:

```sh
# Run from inside the extracted certificate directory.
CERT="$(pwd)"
cd ..
git clone https://github.com/leanprover-community/mathlib4.git mathlib-frankl
cd mathlib-frankl
git checkout --detach fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lake env lean --version
lake exe cache get
```

Check the version is Lean 4.36.0. If the pinned cache is unavailable,
build the pinned Mathlib and dependencies using its ordinary build
instructions. Setup can require network access; the actual saved-source
certificate replay is offline and uses no solver or external oracle.

## Fresh kernel replay

While still in the Mathlib checkout (so Lake provides the correct
Lean import paths), run:

```sh
lake env python3 "$CERT/replay.py" --fresh --jobs 2 \
  --out "$CERT/build" | tee "$CERT/replay.log"
```

If running this command in a shell that supports `pipefail`, enable it
beforehand; otherwise also inspect the final successful completion marker.
Alternatively supply the exact built dependency paths manually to the
script with `--lean-path` and the toolchain executable with `--lean`.

The replay script compiles the complete transitive source closure in
topological order, passes `-DwarningAsError=true` to Lean, and stops if
any module fails. This is a large exact proof corpus; allow plenty of
time, memory, and disk space for regenerated compiled artifacts. Two
workers are a conservative starting point rather than a guarantee of
particular runtime or resource consumption. Do not replace kernel checks
with host-language `native_decide` or assumed arithmetic.

Completion should include:

```
'FranklEntropy.Packed38318.union_closed_frequency_gt_38318' depends on axioms: [propext, Classical.choice, Quot.sound]
PASS EntropyFinal38318WF (3280/3280)
STRICT REPLAY COMPLETE ['EntropyFinal38318WF']
```

The authoritative theorem is in `lean/EntropyFinal38318WF.lean`:

```lean
theorem union_closed_frequency_gt_38318 {X:Type}[DecidableEq X]
    (F:Finset (Finset X))(hF:F.Nonempty)
    (hc:∀A∈F,∀B∈F,A∪B∈F)(hne:∃A∈F,A.Nonempty):
    ∃x:X,(19159/50000:ℝ)<setFrequency F x
```

There are no caller-supplied scalar or numerical hypotheses. Its
standard three Lean axioms are printed by the final source.

## Verification already performed

The strict complete dependency build finished on 3 December 2026
at 09:31 UTC. Independent checking of the mathematical argument and the
rational/interval numerical proof was also completed. An independent
agent checked the immutable archive manifest and import closure (all
3,280 local modules, 8,550 local import edges), compared archived sources
to the checked build and independently recompiled the final theorem
against the checked dependencies, obtaining the same compiled result
and the same three-axiom report. A second complete clean replay from
nothing is not claimed here. The supplied script permits it.

## Provenance and scope

Research owner: Jaime Nistal, Conjecture Lab. This research, manuscript,
proof development, exact computational certification and Lean
formalization were produced with substantial assistance from OpenAI
Codex (Asri), with independent AI checking. The mathematical proof
builds on prior entropy methods and credits the cited authors,
especially Gilmer, Chase–Lovett and Costa–Sadhu. The manuscript compares
with the November 2026 announcement by Quantavane while making no
claim of priority or record status. The work is not externally
peer reviewed.

The archive is smaller than the ordinary GitHub single-file limit,
and every unpacked source module is under 3 MB. It can be made
available as a GitHub release artifact or as a dedicated source tree
linked from the manuscript. Preserve the archive's exact original hash.
