# Quantitative Baxter: complete grouped exact proof

Jaime Nistal; AI-assisted research by OpenAI Codex. Private canonical artifact, 4 December 2026 UTC. No external publication, intake, registration, or author outreach is asserted.

## Result
Full answers to **Questions 1–4** of Michel Alexis, Gevorg Mnatsakanyan, Kristina Oganesyan, *Quantitative possibilities for Baxter's theorem in nonlinear Fourier analysis*, [arXiv:2610.01711v1](https://arxiv.org/abs/2610.01711v1), 1 October 2026, DOI 10.48550/arXiv.2610.01711; pp.4–5 and §7. The source already proves the radius upper bound 1 and lower bound 1/sqrt(3). The new proof gives τ=1 exactly, plus split and joint norm and fixed-amplitude-cap counterexamples.

- Literal endpoint: `BaxterNLFT.all_four_baxter_questions` in `BaxterAllQuestions.lean`.
- Q1 false: actual finite ordered SU(1,1) transfer products, all native amplitudes admissible (<1), fixed off-diagonal Wiener mass B>1 and arbitrarily large native l¹.
- Q2 false: actual finite ordered SU(2) transfer products, normalized exterior outer, bounded joint Wiener norm and arbitrarily large native l¹.
- Q3: τ=1, all two-sided square-summable native potentials with source normalized outer, arbitrary η>0 gap. Exact sufficient norm bound B/(1−B²)^(3/2). Strict actual mean-log-to-canonical bridge with no Wiener hypothesis on the original diagonal. For B<1 the boundary log series converges and the source normalized Hardy outer mean-log identity is precisely `NormalizedMeanOuter`; the high-B obstruction is an actual finite zero-free spectral pair with uniform b-circle bound <1, whose boundary log series and canonical equality are also proved. These regimes suffice for both directions of the literal sharp radius; no assertion of Hardy classification at boundary singular data is made.
- Q4 false for every positive cap, so every nonvacuous cap 1−η in the source. The same actual echo gives bounded joint data and cap arbitrarily small.

All negative results quantify arbitrary mass/constants, not fixed finite degree. Actual finite exterior polynomial zero-free on the closed reciprocal disk is stronger than Hardy outerness. Q2's printed D is interpreted as the source's consistent exterior D* convention; this is explicitly discussed. Stronger weighted phase, sharp multiplicative norm, Lipschitz and boundary statements from the earlier mathematical draft are excluded from the core formal claim.

## Verification

Staged strict 67/67 and independent source-only fresh 67/67 PASS, all 67 Lean .olean hashes byte-identical. Exact grouped source SHA256 eb932f9bf1a8dfdfb6e8fd7de9f2abe57ef10e89fe32925a73fe64ff49750133; final object SHA256 d02fba75b46649bc50f466059ef95004e3a899206e614a34c4e19768cf06d7cc. Every printed endpoint uses only propext, Classical.choice, Quot.sound. No local proof object supplied in this archive. See MODULES.txt, IMPORT-GRAPH.json, SOURCE-MANIFEST.sha256, STAGED.json, FRESH.json, staged-logs/, logs/, FRESH-REPLAY.log, INDEPENDENT-FINAL-AUDIT.md.

Use `paper.tex` and `paper.pdf` for the human-readable proof and prior attribution. This is one grouped result, not separate micro-filings. Original-source identities, earlier periodic construction, and general spectral-factor instability credited; bounded priority search is not exhaustive.

## Replay

Pinned Lean 4.36.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The exact dependency-only Mathlib and its pinned package build directories must be available; no local proof objects are required. Set LEAN to the pinned lean executable and MATHLIB_LEAN_PATH to the colon-separated dependency-only .lake/build/lib/lean roots. Run `bash replay.sh`; it creates an isolated output directory and invokes the guarded checker serially in canonical module order. The checker uses `-DwarningAsError=true -j1`, ≥5.5GiB preflight, ≤2.5GiB process RSS guard, and stop if sustained available memory <4GiB. `sha256sum -c SOURCE-MANIFEST.sha256` checks source integrity. Linux /proc memory accounting is used by the guard.

The primary source and all mathematical references are bibliographically cited in the manuscript. No third-party source is relicensed by this archive.

