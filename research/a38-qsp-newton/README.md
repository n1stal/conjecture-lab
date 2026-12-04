# Symmetric quantum signal processing: undamped Newton fails at arbitrarily small target norm

Jaime Nistal, Conjecture Lab. AI-assisted research and proof by OpenAI Codex.

## Main result

We answer the Newton part of Open Quantum Problems A38 negatively:
https://openquantumproblems.com/p/A38 , based on Dong, Lin, Ni and Wang,
SIAM J. Sci. Comput. 46 (2024), A2951–A2971,
https://doi.org/10.1137/23M1598192 ,
https://arxiv.org/abs/2307.12468v1 (Algorithm 3.1 in the PDF;
Algorithm 1 in the arXiv HTML version), and Lin's ICM survey
https://arxiv.org/abs/2510.00443v2 §9.

For every ε>0 there is a genuinely nonzero even polynomial f of exact degree 2m,
with real reduced Chebyshev coefficients c, such that
||f||_∞,[-1,1] < min{ε,1}. For the actual physical symmetric QSP product and
actual coefficient map F, F(0)=0 and DF(0)=2I. The first Newton update is
uniquely c/2. At these phases, the actual response equals 1 at x=1/√2.
The second undamped linear update DF(c/2) v = c−F(c/2) is inconsistent.
Thus no positive uniform-norm radius independent of degree guarantees
global convergence for that iteration. The separate FPI, adaptive damping,
line search, and other globalized algorithms are not resolved. No practical
minimal failure degree or exhaustive novelty claim.

## Proof and verification

The mathematical proof is in paper/paper.pdf and paper/paper.tex. The complete
strict Lean source is under lean/. Main exact endpoint:

    A38.newton_failure_arbitrarily_small

in lean/Solution.lean. The actual complex 2×2 palindromic QSP matrices are in
Physical.lean; the actual Chebyshev coefficient map, its exact finite
sampling inverse and true Fréchet derivative are proved in PolyModel,
ChebModel, Sampling and Derivative. TargetPoly proves actual even degree and
interval bounds. SmallTrig, RudinShapiro, FamilyCoefficients, PulseCore,
BlockPulse and FamilyPulse prove the finite explicit family, its uniform
smallness, and exact physical saturation. No numerical fitting, no surrogate
model, and no assumed analytical bridge.

Lean 4.36.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9.
Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Set LEAN to the pinned lean executable and MATHLIB_LEAN_PATH to colon-separated
dependency-only public object paths (including Mathlib and its Lake packages).
Then, in a suitable standard Linux Lean workspace:

    cd lean
    ./fresh-replay.sh

The script creates fresh isolated output/log paths, checks each module in
MODULES.txt serially with -DwarningAsError=true, and prints axiom receipts.
It has conservative memory guards (start ≥5.5 GiB available, single process
RSS ≤2.5 GiB, sustained available ≥4 GiB); it needs sufficient available RAM.
There are no compiled project objects in this archive.

Fresh isolated replay completed 13/13 on 2026-12-04. All main dependencies
and endpoint use only ordinary Lean axioms propext, Classical.choice,
Quot.sound. No sorry/admit/native_decide or custom axiom declarations.
Replay transcript and per-module receipts are supplied. Independent
mathematical and actual-model semantic audits are supplied; these audits
are not independent extra kernel invocations.

The main discovery, exact mathematical construction, formalization, and
cross-checking were AI-assisted using several OpenAI Codex research agents.
We credit the primary source authors and catalogue, the classical
Rudin–Shapiro construction and existing coefficient-norm and other QSP
synthesis guarantees. Third-party works remain cited, not redistributed.
