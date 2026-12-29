# Reproduce the four-point certificate

Run commands in this directory with ordinary Python 3 (3.10 or later), **without** `-O`. No external model, data, solver or Python packages are needed for the sharp bound.

1. `python3 -B sharp_triangles.py` — the standalone triangle/cone proof. Strict subdivision counts 48, 245, 120, 0; a non-strict control retains 176. See [the argument](SHARP-PROOF.md).
2. `python3 -B r3_graph.py` — independent 72-cell graph proof: 991 edges and no clique of four. Unrefined and non-strict controls admit cliques. See [the argument and the smooth-body corollary](GRAPH-AND-SMOOTHING.md).
3. `python3 -B verify.py` and `python3 -B dual_independent.py` — independent checks on the exact rational multipliers in `dual.json`: 1,092 certificates cover all 17,496 branches.
4. `python3 -B check_controls.py` — checks the six distances of an attaining configuration, the metric from all vertex differences, and rejection of missing or corrupted certificates.
5. `python3 -B boxes.py` — integer rectangles exhaust the four-point possibilities even at 247/200. Alternatively: `g++ -O2 -std=c++17 boxes.cpp -o boxes && ./boxes`. Counts agree at every depth.

Optional corroboration: `node triangles.js` runs a triangular enclosure at the sharp threshold and two larger ones; `python3 -B r2_smt.py` (requires system libz3.so.4) checks the linear-real feasibility problem without coordinate order constraints or saved certificates. At 16/13 it is satisfiable non-strictly, unsatisfiable strictly, and satisfiable strictly after intentionally dropping a pair constraint. Neither optional program is required for verification.

Optional discovery: `make.py` uses NumPy, SciPy (HiGHS) and SymPy to generate dual multipliers. Run it in a *copy* of this directory, as it writes `dual.json`; verification of the released multipliers uses only the standard library. The explicit matching lower witness is provided by the paper and `check_controls.py`, not by the generator.

The recorded [outputs](results.txt) are for the program versions supplied here. From one directory above, use `sha256sum -c SHA256SUMS` to verify the released files. To build the main PDF, run `pdflatex paper.tex` twice there.
