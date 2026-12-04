# Duffus–Sands 1999, two complete distributive-lattice questions
Complete mathematical proof with independent audit, strict staged and fresh isolated Lean 4.36.0 replay. All 14 generated objects (12 project and 2 original pinned dependency modules) were byte-identical; every printed theorem uses only standard Lean axioms. Private research package, no public filing or outreach implied.

* paper.tex: math-first paper, with companion PDF.
* PROOF.md: direct constructive large-cardinality proof.
* OPTIMAL-BASE.md: exact optimal base and matching lower witness proof.
* lean/: actual 12 Lean source modules. The strict literal endpoints are DuffusSands.duffus_sands_eventual, DuffusSands.duffus_sands_optimal_iff, DuffusSands.duffus_sands_sharp, and witness_base_iff. Source uses actual finite distributive lattices, SupIrred, and Birkhoff representation, not a proxy.
* The Lean toolchain is v4.36.0. Mathlib is pinned to fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Use dependency-only MATHLIB_LEAN_PATH and pinned source MATHLIB_SOURCE. Two missing official leaf objects (Order.Irreducible and Order.Birkhoff) can be rebuilt by check-one.py, whose upstream source hashes are pinned. Neither upstream file is redistributed here.
* Replay (after explicit approval and memory guard): from lean/, set DUFFUS_OBJECTS and DUFFUS_LOGS to fresh isolated directories; python check-one.py all. One process only, Linux start≥5.5 GiB available, RSS≤2.5 GiB, stop sustained available<4 GiB. The immutable final manifest records all source hashes, staged/fresh object hashes, checker logs and fresh replay; no proof escapes or external theorem assumptions beyond the pinned standard Mathlib library.
