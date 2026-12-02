# The total domination–annihilation conjecture

## Exact source and prior context

Desormeaux–Haynes–Henning, *Relating the annihilation number and the total domination number of a tree*, Discrete Applied Mathematics 161 (2013), 349–354, conjectured that every finite connected nontrivial simple graph G satisfies
$$
\gamma_t(G)\le a(G)+1.
$$
The original problem came from Graffiti.pc, and this exact modern formulation appears as Conjecture 1 in Marko Jakovac, arXiv:2609.10795v2 (2026-09-11). The minimum-degree-at-least-three case, trees and other special graph classes were already known; Jakovac proves the entire minimum-degree-two case and explicitly leaves graphs with pendant vertices as the final open case (§4). A broad search for later proof found no full result. Our argument covers all graphs in the original statement, including the remaining minimum-degree-one case.

Here $\gamma_t(G)$ is the minimum cardinality of a vertex subset meeting the open neighborhood of every vertex, including the chosen vertices. The annihilation number $a(G)$ is the maximum size of a subset A with total degree at most m=|E(G)|; exchanging a higher-degree member for a lower-degree excluded vertex shows this is equivalent to the usual nondecreasing degree-sequence definition. We prove the result with two estimates, one of which strengthens the conjecture at cutoff degree at least three.

## 1. A weighted hypergraph covering lemma

Consider a finite family of nonempty subsets of a finite variable set, where there are no empty constraints (constraints of size at least three can be truncated to three). Let n be the number of variables and m_i the number of constraints of size i (using m_3 for size at least three), counting labels separately even when their subsets agree. There is a hitting set of size at most
(2n+4m_1+2m_2+m_3)/6.
For a singleton choose its unique variable and delete all constraints containing it: the potential decreases by at least 6. Once no singleton remains, assign weight 2 to a pair and 1 to a triple. If a variable meets constraints of total weight at least 4, choose it, remove it and the constraints it hits; this lowers the potential by at least 6. Otherwise pairs are disjoint and each endpoint lies in at most one triple. For a pair {x,y}, choose an endpoint lying in a triple if one exists, remove both variables and the pair and every constraint hit by the chosen endpoint, and shrink the remaining triple incident with the other endpoint, if any, to a pair. The removed pair, two variables, chosen-endpoint triple and possible +1 shrinking penalty yield a net potential drop at least 6. If neither belongs to a triple, removal of the pair and both variables already drops 6. Lifting the hitting set is immediate because the chosen endpoint meets every removed edge, and remaining shrunk constraints are stricter.

With only triples, total incidence constraint is ≤3 per variable, so m≤n. The standard triple-cover estimate $4\tau\le n+m$ implies $6\tau\le2n+m$. For self-contained formal proof we rederive the triple-cover estimate: greedily choose any variable contained in at least three constraints and delete it and its hit constraints; otherwise each variable is in at most two. Remove isolated variables. Degree-two variables can be viewed as edges of a subcubic dual multigraph on constraints. Selecting a matching of size at least one quarter of the number of these edges allows its matched pairs of constraints to be covered using one variable each, and remaining constraints one at a time. The matching lower bound has an elementary induction: an edge incident with a vertex of degree ≤2 or an edge in a parallel pair allows deletion of its two endpoints and at most four edges. Otherwise every nonisolated component is simple cubic. A longest path has an endpoint with three distinct neighbors on the path; two lie at positions of the same parity, producing an even cycle. Choose alternate cycle edges as a matching and delete its vertices, removing at most twice as many edges as vertices, again paying four edges per chosen match. This supplies the bound with no external matching assumption.

## 2. Exact degree-weighted total domination

Let G have no isolated vertices or components of order two. Write n_i for the number of vertices of degree i, using n_3 for degree at least three. We establish
$$
6\gamma_t(G)\le5n_1+4n_2+3n_3.
$$
For each support vertex v adjacent to a leaf, preselect v. Let r_v be its number of leaf neighbors. Each leaf lies at exactly one support; thus sum r_v equals n_1. If a support has no nonleaf neighbor, its entire component is a star with at least two leaves; choose one of its leaves as well. If a degree-two support with one leaf and no support neighbor has only one nonleaf neighbor, preselect that neighbor as well, choosing each such neighbor only once. The latter correction is crucial to avoid producing a costly singleton residual constraint.

Remove the selected variables and the leaf variables from the remaining set-cover instance. The remaining constraints are the neighborhoods of vertices not yet dominated by a preselected vertex, restricted to remaining variables, and truncated to at most three elements. They are nonempty: the all-leaf support components and degree-two supports with their singleton residual neighborhoods were handled explicitly. Every remaining graph vertex is covered by solving this residual instance with the weighted hypergraph lemma from Section 1 (the formal model permits arbitrary nonempty sizes and performs truncation internally).

The count can be organized as follows. Give each nonleaf vertex of degree two budget 4 and every other nonleaf budget 3, and attach the budgets 5r_v of the leaves to their support v. Ordinary support vertices cost 6 to preselect. If their constraint survives, it has size at least two when r_v=1 and weight at most 2; if r_v≥2, its weight at most 4 is paid by the additional leaf budget. Pure-star centers cost 12 (the center and one leaf), paid by their own budget plus at least two leaf budgets. Degree-two supports with one leaf and no support neighbor have total budget 9, leaving 3 after preselecting them; their unique nonleaf neighbors are selected as a single set U, whose size is at most the number of such supports. For each vertex in U, the neighborhood constraint has already been hit by a selected support. Its ordinary free-variable budget is at least 3, contributing the remaining 3 units toward its selection, so its 6-unit cost is covered. All other free variables use 2 for their variable contribution, plus at most 2 for a degree-two constraint or 1 for a degree-at-least-three constraint. Summing these local budgets yields the displayed estimate.

If maximum degree is at most d≥3, then each vertex budget on the right is at most 6−3deg(v)/d; the degree sum is 2m. Hence
$$
m\le d(n-\gamma_t(G)).
$$
This rederives the known bounded-degree linear Vizing-like theorem of Henning (J. Graph Theory 49, 2005, 285–290; DOI 10.1002/jgt.20082), with the erratum by Shan–Kang–Henning (JGT 54, 2007, 350–353, DOI 10.1002/jgt.20223), for all finite graphs with no components of size one or two, by an independent argument.

## 3. Unbounded degrees: the degree-excess estimate

For any integer d≥3 and G as in Section 2 define
$E_d=\sum_v\max(0,\deg(v)-d)$.
We prove
$$
m-E_d\le d(n-\gamma_t(G)).
$$
Induct on n+m. If all degrees are at most d, use the bounded-degree result. Otherwise choose u of degree >d. If u has a nonleaf neighbor v such that every remaining neighbor w≠u of v satisfies deg(v)+deg(w)≥4, delete uv. Both endpoints still have positive degree, and no degree-one pair becomes adjacent: u still has degree at least three, and the condition handles v. No other degrees change. The edge count drops by one and E_d by at least one, so m−E_d cannot decrease. A total dominating set in the smaller graph is one in G.

If no such v exists, each neighbor of u is either a leaf or a degree-two vertex with its other neighbor a leaf. Those terminal leaves are distinct and not adjacent to u. This isolates the component of u as a hairy star: let q=deg(u) and b the number of length-two branches. It has 1+q+b vertices, q+b edges, and E_d≥q−d. If b>0, select its center and the b degree-two neighbors. Then n−|D|=q, while m−E_d≤b+d≤2q≤dq. If b=0 select center and a leaf; m−E_d≤d≤d(q−1). Remove this component, apply the inductive hypothesis to the remainder, and combine the total dominating sets; both m and E_d are additive across disjoint components.

## 4. Low cutoff degree: a two-phase BFS construction

Every connected nontrivial graph admits a total dominating set of size at most
(m+n_1+2)/2.
Take a root r, assign each vertex its shortest-path depth, and choose one parent edge for each nonroot vertex. These n−1 edges are distinct. Write c=m−n+1 for the number of other edges. For phase p=0 or 1 color depth k by the parity of floor((k+p)/2). A vertex has both colors among its neighbors if it has one neighbor at depth k−1 and one at depth k+1, because these two depths differ by exactly two. Every nonroot vertex has a parent at depth k−1. If it has a same-level neighbor, that neighbor and the parent have different colors in at least one of the two phases.

Call a vertex bad if it lacks both colors among its neighbors. Any bad nonleaf vertex other than r has an incident non-parent edge: it has at least two neighbors, one of which is not its parent, and badness precludes successors. Each non-parent edge contributes at most two bad-nonleaf endpoint incidences counted across both phases. Indeed, on an edge connecting different depths, the earlier-depth endpoint sees a successor, hence is never bad unless it is the root (excluded). On an edge connecting equal depths, each endpoint is not bad in at least one phase, by its same-level neighbor. Consequently the total number of bad nonleaf, nonroot vertices over both phases is at most 2c. Counting all leaves and possibly r, some phase has at most n_1+c+1 bad vertices.
Take each color class and add to both an arbitrary neighbor of every bad vertex. These two sets both totally dominate G. Their cardinalities sum to at most n+(n_1+c+1). The smaller set is therefore of size at most (m+n_1+2)/2. The proof requires neither a tree-decomposition theorem nor an external domination estimate.

## 5. Exact annihilation cutoff and conclusion

Let A be an annihilating vertex set of maximum cardinality and, among those, minimum total degree; write a=|A|. Then all inside degrees are at most all outside degrees (otherwise exchange). Since m>0 and all degrees sum to 2m, the complement is nonempty. Let d be its smallest degree. Maximality gives
$$
\sum_{v\in A}\deg(v)\le m < \sum_{v\in A}\deg(v)+d.
$$
If d≥3, all degrees in A are ≤d and all outside >=d, and hence
$$
m-E_d=d(n-a)+\sum_{v\in A}\deg(v)-m.
$$
Section 3 implies $d\gamma_t\le da+m-\sum_A\deg < d(a+1)$, so $\gamma_t\le a$, strictly stronger than the conjecture in this case.

If d=2, all leaves belong to A, and all other vertices in A have degree exactly two. Thus sum_A deg=2a−n_1 and m+n_1≤2a+1. Section 4 yields 2γ_t≤m+n_1+2≤2a+3, so integer γ_t≤a+1.

If d=1, every vertex in A has degree one, so m<a+1 and m≤a. Connectivity gives n≤m+1 (parent edges), and the whole vertex set totally dominates. Therefore γ_t≤n≤a+1. The special order-two graph is included here. These exhaustive cases establish the conjecture for every original graph.

## 6. Graffiti.pc Conjecture 299 (2007)

A distinct related full conjecture is listed as open in *Written on the Wall II*, entry 299 (announced March 1, 2007), p.175 of the November 6, 2026 PDF: https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=175 . It asserts that for every connected simple graph of order greater than two, the total domination number is at most the annihilation number plus the number of degree-two vertices.

If there is at least one degree-two vertex, the theorem in Section 5 immediately implies this. Otherwise the annihilation cutoff cannot equal two, so Section 5 gives the stronger conclusion γ_t≤a at cutoff at least three. For cutoff one, A consists of degree-one vertices and m=|A| by the annihilation slack condition. Connectivity gives m≥n−1 and A is proper, so |A|=n−1. No two leaves can be adjacent in a connected graph of order ≥3. Thus every member of A is adjacent to its unique omitted vertex, and selecting that vertex and one leaf totally dominates. Since a=n−1≥2, again γ_t≤a. This resolves all cases.

Do not confuse entry 299 (or the exact 2013 +1 conjecture) with entry 298. The latter has the C4-free characteristic function instead of the constant 1. The full 2013 theorem alone is not the claimed solution to that stronger source statement.

## Formal verification status

All sections including the bounded-degree base theorem are strictly Lean-verified, with no added axioms or unproved assumptions. The actual Mathlib SimpleGraph source model bridge is strict in TDSource. The selected final theorem TotalAnnihilation.desormeaux_haynes_henning_conjecture in Solution discharges the intermediate bounded-degree hypothesis using TDLeafFinal.bounded_vizing, and has only standard axioms [propext, Classical.choice, Quot.sound]. The separate entry 299 theorem is checked in TDGraffiti299. An independent clean replay from source-only copies of the full original proof passed. Neither the original authors nor a human referee have yet endorsed this proof.

## Graffiti.pc Conjecture 298: four-cycle strengthening

The complete supplement [GRAFFITI298-PROOF.md](GRAFFITI298-PROOF.md) proves the additional original conjecture for every finite connected graph of order at least three and is part of this result. It uses actual (not necessarily induced) four-cycles, preserves the cycle edges while deleting noncycle leaf edges and forming a spanning cycle-rooted subgraph, and proves the requisite stronger inequality without further assumptions. The selected Lean declaration is TotalAnnihilation.graffiti298_simple.
