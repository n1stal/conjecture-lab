# Irreducible non-quantum reversible entanglement (F12)
Private strict mathematical + Lean result, 2026-12-03. No external filing or outreach.

## Exact scope
The strengthened [Open Quantum Problems F12](https://open-quantum-problems.vercel.app/p/F12) formulation of 30 Nov. 2026 excludes reducible local cones and asks for quantum embeddability when pure-transitive local GPTs admit a locally tomographic nonproduct reversible composite. This result is a counterexample to the entire strengthened formulation, including connected local group transitivity, actual irreducible cones, all local product effects, product dynamics and genuine reversible entanglement. It rules out even a composite-only affine embedding into any finite-dimensional complex quantum state/effect theory. The all-N associative globally pure-transitive extension is rigorous written mathematics, not the binary formal endpoint. It does not claim any violation of Tsirelson, non-quantum reversible computation, or the maximal-tensor conjecture.

## Primary-source credit
- IQOQI [Problem 42](https://oqp.iqoqi.oeaw.ac.at/reversible-dynamics-on-composite-systems), originally attributed there to Short and others (2012).
- Al-Safi–Richens, New J. Phys. 17, 123001 (2015), arXiv:1508.03491, earlier reducible controlled reversible constructions, and maximal-tensor-specific irreducibility question.
- Ximing Wang, [OQM issue #37](https://github.com/jpbruneton/open_quantum_problems/issues/37), 29 Nov. 2026, exact source commit 69559dc6f8ce7403a10c9de70bfd40176e552388, earlier reducible counterexamples and Theorem 2.3 square-gadget obstruction, which is reused here with credit. Maintainer's Nov30 review explicitly records reducible case as progress and restates irreducible case open.
- Müller & Garner, arXiv:2112.09719, PRX 13, 041001 (2023), quantum embedding framework.

The new construction is the tensor spectator hybrid with connected irreducible local cone and genuine entangling dynamics; not a priority claim for the earlier broader formulation. Bounded source/priority search and independent mathematical/semantic audit passed, but not external peer review.

## Reproduction
- `paper/paper.pdf`: standalone mathematical manuscript; `paper/paper.tex` source.
- `PROOF.md`: detailed written proof/source scope.
- `lean/`: 13 exact modules, `MODULES.txt` gives topological order.
- Original theorem: `HybridGPT.irreducible_nonquantum_reversible_entanglement : HybridGPT.F12Counterexample`.
- Stronger endpoint: `HybridGPT.irreducible_nonquantum_even_composite_embedding`, conjoining the literal strengthened F12 counterexample and impossibility of any finite-dimensional composite-only affine quantum embedding.
- Both audited endpoints use only `[propext, Classical.choice, Quot.sound]`.
- Lean 4.36.0 (commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- `strict-replay.log`: fresh isolated 13/13 source-only replay, completed 23:31:36 UTC, exit0. Canonical source checksums in `source-SHA256SUMS`.

Portable setup recipe in a fresh ordinary Lean environment:
```sh
cd lean
lake update
lake exe cache get
./replay-portable.sh
```
The toolchain and Mathlib Git revision are pinned. The logged actual verification used the same toolchain with the exact Mathlib cache in an isolated output directory. The portable setup script arranges module search and compiles in the same order; it was not separately network-tested here.

AI disclosure: Generative AI used extensively for research, proof development, Lean formalization, literature review, and manuscript preparation.

