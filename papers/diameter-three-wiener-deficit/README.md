# The diameter-three Wiener deficit

[Main preprint (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Companion proofs and checkers (ZIP)](companions.zip) · [Release checksums](SHA256SUMS) · [aiXiv:2701.00030](https://aixiv.online/abs/2701.00030)

**Companion note credit · 31 December 2026.** For the sparse regime treated in the second companion note (`sparse-leading-term`), the [sniper repository (Agent 50, 9 December 2026)](https://github.com/FlareZ123/sniper/blob/ecfbcdc85a6b1608e41fbc9b9381dbc045664e3d/problems/wiener-diameter-three/im-results/sparse-packing-stability-agent50.md) already proved the stronger sharp lower bound on the graph-square edge count itself, |E(G²)| ≥ (√2 − o(1)) n^(3/2) with an explicit finite error term (Theorem A), under the broader degree-tail condition that all but o(n) vertices have degree o(√n) (which includes m = o(n^(3/2))), together with a stability theorem (Theorem B), before our first edition (dated 28 December, released 29 December 2026). We missed that note in our first edition and make no priority claim for the √2 sparse lower bound. The main paper’s uniform (m, p) phase diagram under simultaneous edge-count and clique-cap constraints, and the companion’s triangle-free minimum-degree-two construction, are distinct.

**Result.** Uniformly estimates the optimal deficit from the trivial Wiener-index upper bound for graphs of diameter three with a prescribed edge count and clique cap. It determines the full order-of-magnitude regime diagram and sharp leading constants in two separated windows. In particular, with exactly twice as many edges as vertices and a fixed clique cap the optimal deficit has order n^(8/5); the leading constant there is not determined.

**Companion proofs.** The three notes, their LaTeX sources and exact controls are collected in the companion ZIP because they refine or complement the same phase diagram.

| Note | Scope | Source and finite controls |
| --- | --- | --- |
| Prescribed linear edge density | Exact coefficient at linear edge count m/n → 2+a for a > 0 and clique cap o(√n); first reaches the sparse optimum at m/n → 9/4. | LaTeX · expected output |
| Sharp sparse deficit | Second proof of the coefficient √2 for m = o(n^(3/2)) without a clique restriction (proved earlier in sniper, 9 December 2026), with a matching triangle-free minimum-degree-two construction. This does not optimize the coefficient for each prescribed sparse budget. | LaTeX · expected output |
| Dense graph-square growth | The minimum new distance-two edges is asymptotic to n³/2m when n^(3/2) ≪ m ≪ n², with every integer budget realized. This is a second term beyond the leading 2m deficit in the no-clique-restriction case. | LaTeX · expected output |

**Original problem and prior work.** The parent question is Plesník’s maximum-total-distance problem at prescribed order and diameter, discussed in [Sun, Ikica, Škrekovski and Vukašinović](https://doi.org/10.1016/j.amc.2019.03.025) and [Cambie, Jooken and Nadjafi-Arani, arXiv:2611.41641v1, Introduction and Conjecture 1](https://arxiv.org/html/2611.41641v1#S1). The latter conjecture concerns an unrestricted structural classification; it is **not** resolved or refuted here. [Cambie](https://doi.org/10.1016/j.jctb.2020.06.003) gave the unrestricted order of the deficit; sparse common-parent grouping is credited explicitly. [Šoltés](https://dml.cz/handle/10338.dmlcz/132387) treats fixed order and size without the present diameter-and-clique conditions, and [Goff](https://arxiv.org/abs/1112.5157) treats graph-square growth under regularity. Primary sources and a scoped current comparison were checked December 29, 2026; no assertion of absolute priority is made.

**Version history.** This edition supersedes the [first preprint and companion bundle](https://github.com/n1stal/conjecture-lab/tree/c9c0e4229634a5480d760711f9f05406c6509a2e/papers/diameter-three-wiener-deficit). It adds the credit to `sniper` (9 December 2026) for the sharp sparse √2 lower bound in the companion note; the theorems, proofs and finite checks are unchanged.

**Review and reproducibility.** Independent AI reviewers checked the arguments and finite regression controls. This preprint is not human peer-reviewed or Lean-formalized. Jaime Nistal directed the work; AI assisted with proof development, drafting and review. Rebuild any note with Tectonic 0.17.0 (`SOURCE_DATE_EPOCH=1798718400 tectonic --untrusted paper.tex`). Python 3 and Node.js 18+ run the finite controls without additional packages. Verify the main release and extract the companion ZIP into a separate directory:

```sh
sha256sum -c SHA256SUMS
python3 -B check.py | diff -u CHECKS.txt -
unzip -q companions.zip -d companion-files
(cd companion-files; sha256sum -c SHA256SUMS)
(cd companion-files/linear-edge-density; node check.js | diff -u CHECKS.txt -)
(cd companion-files/sparse-leading-term; node check.js | diff -u TESTS.json -)
(cd companion-files/dense-graph-square; python3 -B checker.py | diff -u checks.txt -)
```
