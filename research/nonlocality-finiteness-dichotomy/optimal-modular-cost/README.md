# Optimal error-free modular-box conversion with one-sided adaptive order

Jaime Nistal, Conjecture Lab, 4 December 2026. Grouped companion to
*Finite versus finite-expected resources for exact bipartite nonlocal
simulation*. AI-assisted research, source development and independent audits.
Not a separate count of the earlier finiteness theorem.

**Exact theorem:** For every integer d >= 2, the minimum expected number
of independent ordinary binary PR boxes for exact mod-d simulation is
the classical uniform-bit sampling cost
\[
E_d=\sum_{n\ge0}\frac{2^n\bmod d}{2^n}.
\]
It is attained by an actual local query strategy with one delayed bit.
Bob always reads increasing labels and uses only his external input.
The lower bound permits arbitrary ordinary shared/private probability
tapes and arbitrary adaptive separate query orders, at each input pair.
The exact stopped resource count has tail (2^n mod d)/2^n.

This is not a claim that PR boxes are quantum realizable. Knuth–Yao
(1976) and Lumbroso (2013) are explicitly credited for the classical
cost formula; Bodor–Kálmán–Koniorczyk (2022) for prior crossed exact
modular interconversion, including the binary-to-ternary mean 8/3.
The new theorem attains the sharp classical bound under the nonlocal
support constraints for every target size. It uses one-sided adaptive
order, not a quantum indefinite causal-order claim.

## Paper and reproducibility
- paper.pdf: six-page mathematical manuscript, final TeX in paper.tex.
- PROOF.md: same human-readable proof in Markdown.
- reference.py: independent explanatory local-callback implementation and
  exact finite check. It is not a substitute for the all-d symbolic theorem.
- lean/: complete ten-module source-only proof closure.
- STRICT-REPLAY.log: fresh isolated serial replay using the pinned toolchain,
  all 10 modules successful, warning-as-error, and only the standard axioms
  propext, Classical.choice, Quot.sound on the principal endpoints.
- SOURCE-SHA256.txt and SHA256SUMS: source and archive integrity.

Lean version 4.36.0, Mathlib pinned at
fc4f59e577feb1a4956671bc04ac18aaaf8cd842. In a clean checkout with
the pinned Lake manifest, obtain the Mathlib cache in the ordinary way
(lake exe cache get), then run ./replay-portable.sh. The script checks
only the ten listed exact modules, with one Lean process and warnings
treated as errors. The repository-independent fresh replay receipt is
included; optional reference.py uses only standard-library Python.

Key endpoints:
- OptimalModPR.optimal_exact_modular_conversion:
  actual local delayed-bit query tree, no repeated labels, exact
  synchronized terminal depths and unique compatible physically paired
  words, independent PR product law, exact mod-d output, total terminal
  mass one, and optimal distinct-query mean.
- OptimalModPR.ordinary_seed_expected_lower_at_input:
  arbitrary ordinary probability tape, AE perfect support from averaged
  forbidden zero cells, genuine NS cyclic uniformity, dyadic local halt
  counts and integrated expected total-cost lower bound, pointwise any input.
- OptimalModPR.machineRun_good, terminal_trace, raw_terminal_unique,
  physical_leaf_mass, exact_final_law, protocolMean_optimal:
  components of the actual upper strategy.
- OptimalModPR.ordinary_seed_expected_lower_tsum_at_input:
  equivalent summable-tail API.

The lower formal endpoint uses the ordinary local chronological fair-bit
cylinder model, actual per-seed NS law and the projection of resource cost
onto local query counts. The paper proves the semantic bridge from any
physical local protocol, including unbounded adaptive stopping. It does
not pretend to implement a new universal infinite raw protocol semantics
in Lean. The upper construction itself is explicitly modeled from raw
causal query instructions and exact terminal per-label probabilities.

The separate common-fixed-order divisibility theorem is grouped with
this result but has its own independent exact source closure. The
three-box illustration at d=5 in the paper follows mathematically from
the construction and is not a separately counted formal conjecture.

No filing or author outreach is performed by this source package.
