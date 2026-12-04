# Exact nonlocality simulation: grouped proofs

Jaime Nistal · AI-assisted research and Lean formalization with OpenAI Codex.

These three complementary manuscripts constitute one research group. Their separate immutable source replays and precise results are recorded below.

1. [Finite versus finite-expected resources](PROOF.md) · [Paper](paper.pdf). Exact arbitrary finite real bipartite nonsignalling PR simulation with a finite expected number of calls, and a single finite physical quantum obstruction for every preselected finite resource family/budget, including ordinary resource-independent randomization. Polynomial approximation resource bound addresses Forster–Wolf (2011). Fresh strict 17-module replay.
2. [Common definite order](common-fixed-order/PROOF.md) · [Paper](common-fixed-order/manuscript/paper.pdf). For independently supplied heterogeneous binary-input modular boxes in one predetermined fixed common order, exact simulation of an (e)-box with a.s. finite local stopping and arbitrary probability tapes is possible iff (e) divides some finite prefix product of capacities. Also exact average-input finite support/TV bound. Fresh strict 12-module replay. This is **not** a prohibition on all one-sided adaptive orders.
3. [Optimal modular conversion](optimal-modular-cost/PROOF.md) · [Paper](optimal-modular-cost/paper.pdf). Every (d\ge2) has an exact one-sided adaptive-order binary PR protocol attaining the classical optimal sampling cost (E_d=\sum_{n\ge0}(2^n\bmod d)/2^n). The lower endpoint uses the local chronological cylinder semantics, with the physical projection bridge proved in the paper. Fresh strict 10-module replay. Knuth–Yao and Lumbroso are credited for the classical sampling expression, Bodor–Kálmán–Koniorczyk for prior modular interconversion. No indefinite quantum causal-order or physical signaling claim.

All endpoints use only the standard three Lean axioms; mathematical-only corollaries and extensions are explicitly separated in each source package. No human peer review or production registry acceptance is asserted.

## Expanded common-order manuscript

[Full revised proof and exact 16-module verification](common-fixed-order/expanded-v2/README.md) · [Seven-page paper](common-fixed-order/expanded-v2/manuscript/paper.pdf).

The twelve original checked modules are unchanged. The revised proof additionally derives the genuine finite heterogeneous adaptive/crossed transcript bijection and the exact average-input total-variation lower bound, plus the three-PR output-dependent-order synchronized modular-3 conversion with success probability 3/4 and mean four calls. This explicitly answers the three-box order question in Bodor–Kálmán–Koniorczyk (2022), without confusing the particular construction with the separate all-d optimal-cost result. All sixteen modules passed the fresh replay and independent audit.

## Exact homogeneous common-order monodromy classification

[Proof and exact 22-module replay](monodromy-common-order/README.md) · [Six-page paper](monodromy-common-order/paper.pdf).

For a uniform finite permutation box with permutation table π, normalize at reference inputs and form the generated monodromy group G. With a homogeneous mod-q resource and one fixed predetermined common query order, exact almost-sure simulation with arbitrary ordinary tapes is possible if and only if G is solvable and its order divides a power of q; equivalently a fixed finite stopping bound is possible. The raw paired-digit local machine and its shared-tape law are literal, not a surrogate. All 22 modules passed a fresh strict replay and two independent raw semantic audits. This does not apply to general nonsignalling coarse-grainings, heterogeneous resources or dynamic/unequal local orders.
