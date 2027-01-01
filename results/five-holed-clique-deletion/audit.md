# Barbados 2024 Problem 8 · statement and proof audit

1 January 2027 · Jaime Nistal and Codex (OpenAI)

## Original statement

Linda Cook, Clément Dallard and Nicolas Trotignon, Problem 8 on page 2 in the workshop list maintained by Tung H. Nguyen. The [Oxford copy of 22 March 2024](https://people.maths.ox.ac.uk/nguyent/2024bbd.pdf#page=2) and [Princeton copy of 16 March 2024](https://web.math.princeton.edu/~tunghn/2024bbd.pdf#page=2) ask the same question.

> Is every connected 5-holed graph coconut-separable?

The graph is finite, simple and undirected. A hole is an induced cycle on at least four vertices. In a 5-holed graph each such cycle has length five. The question allows either a clique whose deletion disconnects the graph or two cliques whose union can be deleted to leave a chordal graph. The workshop list also discusses whether the entire class has bounded tree-independence. That is a separate question.

## Formal statement

[Barbados.lean](../../Proofs/Barbados.lean) quantifies over each finite order and all symmetric loopless Boolean adjacency relations on that many labelled vertices. A vertex subset is a predicate. In particular no size bound, disjointness condition or maximality requirement restricts either clique.

- `Walk` permits exactly walks outside the deleted set. `ConnectedAfter` rules out any two separated surviving vertices. The input graph must be nonempty.
- `Hole` uses a listing of at least four distinct vertices. After the first edge, `Rim` requires each successive edge and the closing edge. It excludes every edge that skips ahead, and only the last vertex after the first neighbour can be adjacent to the start.
- Induced deletion leaves the adjacencies between surviving vertices unchanged. `ChordalAfter` therefore asks that the deleted set meet every original hole.
- `CoconutSeparable` is the disjunction in Problem 8. The three explicit holes ensure the witness is genuinely 5-holed. The two-clique argument also covers identical or overlapping cliques and the empty clique.

## Reproduction and safeguards

The mask order in the Lean source matches section 5 of [the paper](../../papers/five-holed-clique-deletion/paper.pdf). A separate reconstruction checked every one of the 441 ordered vertex pairs. It agrees with the 21 masks, including symmetry and the zero diagonal.

The recursion bound of 14 in the hole computation is internal to the test. Exhaustion returns false. The soundness proof follows an arbitrary induced cycle and keeps its remaining vertices in the candidate list until closure. For clique deletion, the proof follows the inclusion and exclusion choices of any clique. Each of three scans adds only vertices witnessed by actual edges from vertices already reached. An insufficient number of scans could prevent a successful check but could not prove connectivity.

Lean v4.35.0-rc2 accepted both declarations using `decide +kernel` for the closed Boolean checks. There is no native evaluation axiom. Running the command in the [result page](README.md) prints the following axiom sets.

```text
'Barbados.counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'Barbados.problem8_false' depends on axioms: [propext, Classical.choice, Quot.sound]
```

An independent AI reviewer compared the formal definitions with both the original question and the graph in the manuscript. The reviewer reconstructed all 21 masks independently and checked every vertex subset. The counts were 42 holes, all pentagons, 151 cliques including the empty clique, and zero clique cutsets. Each of the 11,476 unordered pairs of cliques, allowing repetition, missed a hole. These counts are independent checks. The Lean proof does not rely on the counts. The reviewed Lean file has SHA-256 `5ace3dca4db9019f15149f1f4304e5fb34d2f7af16f1a0d2b6f9418664730e56`.

## Prior work and scope

[Cook et al.](https://doi.org/10.1016/j.jctb.2024.04.006) give structure results for hole lengths at least seven. [Rong Wu](https://arxiv.org/abs/2612.22302v1) studies 5-holed graphs. His Lemma 8.1 supplies the induced-path test used in the written argument. His Example 8.2 becomes chordal upon deletion of one clique. His Theorem 8.3 is a recursive characterization. We have found no earlier resolution of this question in the sources checked.

The search covered the primary works and their identifiers, DataCite titles and descriptions, World Research State, aiXiv, Left to Solve histories, GitHub code and releases, and pinned proof collections. Two results in the same [workshop list](https://people.maths.ox.ac.uk/nguyent/2024bbd.pdf) address [Problem 24 on tournaments](https://github.com/1337isnot1337/solved-conjectures/tree/ef6a3b3942079c7ec15ff94c3f7801d94c559139/results/tournament-triangles-both-sides) and [Problem 30 on square-complementary graphs](https://github.com/1337isnot1337/solved-conjectures/tree/ef6a3b3942079c7ec15ff94c3f7801d94c559139/results/squco-chromatic-number). Indexing limits preclude an absolute priority claim.

Jaime Nistal directed the work. Asri (OpenAI GPT-6.2 Astra Ultra) and AI agents developed the initial finite construction. Codex found the repeated extension and wrote the [paper and Python check](../../papers/five-holed-clique-deletion/README.md), then formalized the 21-vertex instance. The [first edition](https://github.com/n1stal/conjecture-lab/tree/52b023a03f73f3d6fa5e06d0eb54c887aa4b4b9e/papers/five-holed-clique-deletion) predates the Lean proof. Only the finite witness and its answer to the original question are formally checked. No minimal-order claim is made.
